"""Package an offline reading graph. No prover or network runs in the browser."""
import json
from premises import scoped_readings
from sources import ROOT


def generate():
    def read(name):
        return (ROOT / "edition" / name).read_text(encoding="utf8")

    readings = json.loads(read("readings.json"))
    # Apply the I.16 coverage refinement at the six audited calls, even when
    # a later Part imports one of them. Keep all other editorial dependencies.
    audited = {r["id"]: r for r in scoped_readings(readings)}
    texts = {r["id"]: r["english"] for r in json.loads(read("texts.json"))}
    layers = dict(line.split("\t") for line in read("layers.tsv").splitlines())
    fidelity = {k: v for k, v, _ in (s.split("\t") for s in read("fidelity.tsv").splitlines())}
    notes = {}
    for line in read("premises.tsv").splitlines():
        key, *fields = line.split("\t")
        notes[key] = fields
    # Include helpers reached by primary readings. Only these two companions
    # are compared as alternative arguments to the same conclusion.
    needed = set(texts) | {"1.5n", "1.14n"}
    for row in reversed(readings):
        if row["id"] in needed:
            needed.update(audited.get(row["id"], row)["inputs"])
    names = {}
    nodes = {}
    for original in readings:
        key = original["id"]
        if key not in needed:
            continue
        row = audited.get(key, original)
        if not set(row["inputs"]) <= nodes.keys():
            raise ValueError(f"Out of order dependency at {key}")
        own = [names.setdefault(a, len(names)) for a in row["assumptions"]]
        node = dict(title=row["title"], inputs=row["inputs"], own=own)
        if row.get("supplied"):
            node["supply"] = {names[a]: lemma for a, lemma in row["supplied"].items()}
        if key in texts:
            node.update(text=texts[key], layer=layers[key])
            if key in fidelity:
                node["verdict"] = fidelity[key]
        nodes[key] = node
    if set(nodes) != needed or len(texts) != 259:
        raise ValueError("Incomplete graph")
    data = dict(nodes=nodes, ids=list(texts), names=list(names),
                notes={names[k]: v for k, v in notes.items() if k in names})
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    html = read("map.html").replace("/*CSS*/", read("map.css")).replace("/*JS*/", read("map.js"))
    (ROOT / "Assumptions.html").write_text(html.replace("/*DATA*/", payload), encoding="utf8")


if __name__ == "__main__":
    generate()
