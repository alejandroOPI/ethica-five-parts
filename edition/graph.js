const byId = id => document.getElementById(id);
const {texts, readings, signatures, calls, trials, reviews} = JSON.parse(byId("data").textContent);
const statements = new Map(texts.map(row => [row.id, row]));
const routes = new Map(readings.map(row => [row.id, row]));
const proofInputs = new Map(readings.map(row => {
  const used = new Set(row.results.flatMap(name => calls[name]));
  const peers = readings.filter(other => other.id !== row.id && other.results.some(name => used.has(name)));
  return [row.id, peers.map(other => other.id)];
}));
const titles = ["God", "Mind", "Affects", "Bondage", "Freedom"];
const roman = ["I", "II", "III", "IV", "V"];
const disabled = new Set();
const base = id => id.replace(/[a-z]+$/, "");
const part = id => Number(id.split(".")[0]);
const suffixes = {"5.22p":" (prescription)","5.22r":" (comparison)","5.23p":" (constituents)","5.23s":" (source)","5.23d":" (absence)","5.23r":" (comparison)","5.21r":" (report)","5.34r":" (report)","3.3a":" (parallel)","3.3f":" (thought)","3.3m":" (encounter)","3.3b":" (body)","3.3t":" (strict)","2.24s":" (strict)","2.15n":" (necessity)","2.15b":" (constituents)","2.15a":" (sufficiency)","2.15x":" (extra input)","2.15r":" (rules)","2.15s":" (strict)","3.7b":" (parts)","3.7p":" (constitution)","3.6c":" (challenge)","3.6e":" (exchange)","3.6t":" (actions)","3.6w":" (withdrawal)","3.6i":" (partners)","4.4a":" (ascent)","4.4e":" (personal loss)","3.5x":" (parts)","3.6r":" (return)","3.4r":" (renewal)","4.4j":" (joint report)","4.4d":" (supplier)","2.31t":" (contributors)","2.30j":" (joint inputs)","2.30s":" (sources)","2.31a":" (explanation)","2.30a":" (access)","2.31m":" (same rule)","2.31d":" (two dates)","1.29t":" (total)","1.29c":" (selection)","1.29b":" (boundary)","1.29u":" (comparisons)","1.29w":" (lives)","1.29s":" (dates)","1.15a":" (absence)","1.18p":" (production)","2.40a":" (answer)","2.40w":" (act)","2.43p":" (occurrence)","2.43s":" (path)","5.3t":" (responses)","4.67m":" (meditation)","4.68b":" (birth)","4.69c":" (courage)","4.70g":" (gifts)","4.71t":" (thanks)","4.72p":" (pact)","4.73d":" (decree)","1.24d":" (production)","1.24x":" (exclusion)","1.24c":" (converse)","1.24r":" (accounts)","2.40f":" (inference)","3.51j":" (joint)","4.33j":" (joint)","4.50a":" (aid)","4.51f":" (favor)","4.52c":" (contentment)","4.53p":" (passion)","4.54r":" (remorse)","4.55w":" (steps)","4.56w":" (panel)","4.57i":" (visitors)","4.58g":" (glory)","4.59m":" (movement)","4.60p":" (parts)","4.61b":" (breadth)","4.62d":" (dates)","4.63f":" (flight)","4.64c":" (causes)","4.65c":" (comparison)","4.66d":" (delay)","5.21d":" (duration)","4.45m":" (mixed)","4.45b":" (schema)","4.46c":" (choice)","4.47a":" (affect)","4.48e":" (error)","4.49t":" (trust)","4.41s":" (signed)","4.42m":" (minimum)","4.43d":" (diversion)","4.44m":" (magnitude)","4.37e":" (exchange)","4.37b":" (schema)","4.38r":" (repertoire)","4.38b":" (schema)","4.39s":" (synchronization)","4.39b":" (schema)","4.40j":" (joint)","4.40b":" (schema)","4.40l":" (lines)","4.31s":" (safeguard)","4.31b":" (schema)","4.32j":" (judgments)","4.32b":" (schema)","4.32t":" (trials)","4.33e":" (exposure)","4.34a":" (attack)","4.35t":" (task)","4.35b":" (schema)","4.36s":" (student)","4.36b":" (schema)","4.25p":" (purpose)","4.25b":" (schema)","4.26q":" (questions)","4.26b":" (schema)","4.27c":" (comparison)","4.27b":" (schema)","4.28p":" (profile)","4.28b":" (schema)","4.28e":" (priority)","4.29c":" (causal)","4.30l":" (loss)","4.19d":" (direction)","4.19b":" (schema)","4.20m":" (minimum)","4.20u":" (credit)","4.20d":" (duration)","4.21p":" (plans)","4.21a":" (act)","4.22p":" (priority)","4.22b":" (schema)","4.23e":" (exercise)","4.24r":" (report)","4.24b":" (schema)","4.24s":" (sources)","4.13s":" (salience)","4.14i":" (impulses)","4.15s":" (sources)","4.15o":" (rivals)","4.16d":" (discount)","4.16x":" (extinction)","4.17r":" (ranking)","4.18p":" (paired)","4.7i":" (impulses)","4.7c":" (calls)","4.7b":" (competition)","4.8j":" (judgment)","4.9s":" (salience)","4.10s":" (salience)","4.11r":" (ranking)","4.11q":" (question)","4.12r":" (ranking)","4.12o":" (noon)","4.1e":" (entries)","4.1f":" (forecast)","4.2i":" (isolated)","4.2v":" (variation)","4.2l":" (loop)","4.3o":" (outsiders)","4.4r":" (risk)","4.5c":" (contrast)","4.6m":" (monotone)","4.6a":" (ascent)","4.6f":" (forever)","4.6p":" (passion)","3.54i":" (intention)","3.54a":" (answer)","3.55d":" (distinction)","3.55c":" (censure)","3.56g":" (grouping)","3.56h":" (changes)","3.56w":" (demands)","3.57r":" (roles)","3.57b":" (bodies)","3.58j":" (judgment)","3.58c":" (contributor)","3.59d":" (diagnosis)","3.59w":" (withdrawal)","3.59m":" (mental replay)","3.59c":" (trace)","3.59f":" (failures)","3.59b":" (interventions)","3.49a":" (allocation)","3.49p":" (portrait)","3.50f":" (forecast)","3.50r":" (reversal)","3.51v":" (variation)","3.51u":" (uniform)","3.52i":" (immediate)","3.52m":" (recall)","3.52d":" (delay)","3.53r":" (reflection)","3.53g":" (degree)","3.53w":" (routes)","3.42w":" (venues)","3.43r":" (rehearsal)","3.43b":" (reply)","3.44w":" (winning)","3.44b":" (overlap)","3.45o":" (outlook)","3.45t":" (target)","3.46c":" (classification)","3.47o":" (outlook)","3.47i":" (inhibition)","3.48d":" (description)","3.48b":" (budget)","3.37r":" (recruitment)","3.37m":" (monitor)","3.38f":" (frustration)","3.38b":" (blockage)","3.39d":" (dilemma)","3.39p":" (prospect)","3.40e":" (echo)","3.40o":" (omission)","3.41e":" (echo)","3.41k":" (stranger)","3.42n":" (notice)","3.42a":" (attribution)","3.42b":" (beginning)","3.42g":" (message)","3.5n":" (network)","3.35b":" (bond)","3.35t":" (tie)","3.35g":" (loss)","3.36r":" (recall)","3.36w":" (wish)","3.36l":" (absence)","3.31b":" (backing)","3.31a":" (attachment)","3.31l":" (linked)","3.31e":" (emulation)","3.32f":" (forecast)","3.32j":" (joint)","3.33f":" (forecast)","3.34f":" (forecast)","3.34r":" (report)","3.34i":" (intervals)","1.30d":" (direct)","1.30f":" (finite)","1.30g":" (growth)","1.30n":" (natures)","1.30l":" (names)","1.31r":" (contrast)","1.31b":" (bearer)","1.31c":" (requirement)","1.32a":" (event)","1.32d":" (exercise)","1.32f":" (suppliers)","1.32e":" (eternal)","1.32h":" (histories)","1.32t":" (operation)","2.1t":" (acts)","2.5r":" (roles)","2.5t":" (thought)","2.6r":" (roles)","2.6s":" (source)","2.6l":" (survival)","2.6a":" (assignment)","2.6v":" (contrast)","2.6i":" (mode)","2.7n":" (names)","2.7m":" (identity)","2.7p":" (converse)","2.7d":" (biconditional)","2.7t":" (acts)","2.7a":" (analysis)","2.7i":" (inputs)","2.7s":" (source)","2.7c":" (cost)","2.7b":" (contents)","2.7w":" (models)","2.8e":" (expression)","2.8t":" (mode)","2.8p":" (transfer)","2.8w":" (dates compared)","2.4c":" (candidates)","2.4d":" (profiles)","2.4a":" (content)","2.4m":" (multiplicity)","2.3c":" (candidates)","2.3b":" (analysis)","2.3f":" (formation)","2.3o":" (obstruction)","2.1n":" (names)","2.1p":" (rules)","2.1f":" (growth)","2.1c":" (common)","2.1r":" (regress)","2.2n":" (names)","1.31g":" (gap)","1.31a":" (act)","3.28m":" (means)","3.28b":" (body)","3.28r":" (remedy)","3.29r":" (rehearsal)","3.29j":" (joint)","3.29s":" (spectator)","3.30r":" (rehearsal)","3.30a":" (agency)","3.25o":" (outlook)","3.25a":" (aim)","3.26o":" (outlook)","3.26j":" (judgment)","3.27d":" (display)","3.27m":" (marks)","3.27e":" (emulation)","3.21o":" (outlook)","3.21g":" (grades)","3.21u":" (uniform)","3.22o":" (outlook)","3.22r":" (role)","3.23o":" (outlook)","3.23u":" (uniform)","3.23i":" (imitation)","3.24o":" (outlook)","3.24l":" (levels)","3.17f":" (features)","3.17w":" (weights)","3.18d":" (dates)","3.18r":" (rules)","3.19o":" (options)","3.19b":" (baseline)","3.20o":" (options)","3.20r":" (release)","3.14p":" (pair)","3.14i":" (images)","3.15f":" (features)","3.15n":" (net)","3.15d":" (desire)","3.16f":" (features)","3.16s":" (similarity)","3.16a":" (attribution)","3.12o":" (options)","3.12c":" (carrier)","3.12s":" (support)","3.12r":" (replay)","3.12b":" (bound)","3.12d":" (duration)","3.13o":" (options)","3.13f":" (fade)","3.13m":" (memory)","3.13l":" (loss)","3.13r":" (recovery)","3.13q":" (request)","3.9m":" (moves)","3.9a":" (access)","3.9p":" (profile)","3.9o":" (origins)","3.10t":" (transfer)","3.10v":" (variation)","3.10j":" (judgment)","3.10a":" (affirmation)","3.11p":" (scales)","3.1e":" (isolated)","3.1j":" (joint)","3.1c":" (counts)","3.2b":" (edges)","3.2h":" (gap)","3.2g":" (classes)","3.2c":" (calculation)","3.2t":" (chains)","3.2s":" (dates)","3.2m":" (motion)","3.2d":" (decree)","3.3e":" (isolated)","3.3h":" (hidden)","3.3s":" (sensitivity)","3.4l":" (loss)","3.4w":" (withdrawal)","3.5c":" (essential)","3.6m":" (moves)","3.6b":" (bypass)","3.7m":" (moves)","3.7r":" (recovery)","3.8m":" (moves)","3.8u":" (unimpeded)","3.8l":" (limit)","2.45r":" (report)","2.45d":" (duration)","2.46r":" (report)","2.46q":" (queries)","2.46c":" (contact)","2.47r":" (report)","2.47e":" (encounter)","2.47n":" (names)","2.49r":" (replay)","2.49c":" (certainty)","2.49e":" (evening)","2.40r":" (report)","2.40c":" (common)","2.40i":" (images)","2.41g":" (global)","2.41u":" (answer)","2.42g":" (global)","2.43r":" (report)","2.43c":" (certainty)","2.44a":" (grounded)","2.44r":" (rivals)","2.44s":" (evening)","2.44e":" (eternity)","2.32r":" (report)","2.32v":" (representatives)","2.32t":" (truth)","2.33k":" (retention)","2.33r":" (report)","2.33s":" (scope)","2.33t":" (transfer)","2.34j":" (judgment)","2.34d":" (tests)","2.34x":" (scale)","2.35j":" (judgment)","2.35x":" (correction)","2.34b":" (record)","2.34l":" (local)","2.35b":" (stocks)","2.35e":" (encounter)","2.35f":" (freedom)","2.36t":" (total)","2.36c":" (self)","2.36x":" (two perceptions)","2.36r":" (report)","2.36p":" (other ideas)","2.37r":" (report)","2.37s":" (separation)","2.37i":" (inseparable)","2.38r":" (report)","2.38m":" (mark)","2.38p":" (profiles)","2.39r":" (report)","2.39m":" (occasion)","2.39a":" (aptitude)","2.24r":" (report)","2.24l":" (local test)","2.24x":" (exchange)","2.24c":" (constitutive acts)","2.24a":" (additional inputs)","2.24t":" (two parts)","2.24f":" (extra reading)","2.25e":" (separate exercise)","2.25a":" (input test)","2.26e":" (exercise)","2.26x":" (correlated bodies)","2.27e":" (one encounter)","2.25r":" (report)","2.25t":" (responses)","2.25c":" (coupling)","2.25m":" (transmission)","2.26r":" (report)","2.26t":" (removal)","2.26c":" (corollary)","2.26i":" (image)","2.27r":" (report)","2.28p":" (profiles)","2.29p":" (profiles)","2.27f":" (formation)","2.28x":" (inputs)","2.29i":" (identity)","2.29x":" (all orders)","2.28r":" (report)","2.28s":" (scholium)","2.29r":" (report)","2.29c":" (corollary)","2.29s":" (comparison)","2.29m":" (joint test)","2.30r":" (report)","2.30p":" (prior ideas)","2.30e":" (renewal)","2.30o":" (open dates)","2.30w":" (warning)","2.31r":" (report)","2.31s":" (survival)","2.31k":" (corollary)","2.20r":" (report)","2.20t":" (dates)","2.20m":" (comparison)","2.20a":" (chains)","2.20c":" (choices)","2.20s":" (source)","2.20f":" (suppliers)","2.20x":" (omission)","2.20l":" (aligned)","2.20w":" (obstruction)","2.20d":" (steps)","2.21u":" (union)","2.22h":" (exercise)","2.22b":" (direct input)","2.23h":" (reflection)","2.23x":" (silence)","2.21b":" (report)","2.21i":" (individual)","2.22r":" (report)","2.22c":" (conditions)","2.22e":" (exact test)","2.22f":" (rules)","2.22v":" (removal)","2.23r":" (report)","2.23t":" (transfer)","2.23c":" (calendar)","2.17r":" (report)","2.17d":" (duration)","2.17m":" (motion)","2.17c":" (return)","2.18r":" (report)","2.18p":" (appearance)","2.18a":" (archive)","2.18g":" (companions)","2.18k":" (cue test)","2.18i":" (immediate)","2.18s":" (selection)","2.18x":" (ambiguity)","2.19r":" (report)","2.19s":" (supplies)","2.19i":" (interruption)","2.19c":" (contributors)","2.19b":" (first act)","2.19d":" (changes)","2.19x":" (two reports)","2.19v":" (signals)","2.19p":" (positive evidence)","2.14i":" (dates)","2.14w":" (replacement)","2.14t":" (trials)","2.14r":" (report)","2.14d":" (responses)","2.14s":" (settings)","2.14a":" (reversal)","2.14e":" (extension)","2.15g":" (given)","2.15c":" (components)","2.15f":" (formation)","2.15p":" (prediction)","2.15h":" (last step)","2.15w":" (ancestry)","3.11c":" (counts)","3.11t":" (trials)","3.11e":" (extras)","2.9t":" (occurrence)","2.9r":" (choice)","2.9i":" (test)","2.9p":" (shared inputs)","2.9l":" (paired chains)","2.9w":" (limits)","2.9u":" (all sources)","2.9a":" (comparison)","2.9b":" (selection)","2.9m":" (paths)","2.9c":" (events)","2.9d":" (dates)","2.9s":" (sufficiency)","2.10c":" (modes)","2.10p":" (price)","2.10f":" (essence)","2.10w":" (comparison)","2.10d":" (reciprocal)","2.10s":" (scholium)","2.10m":" (monism)","2.11u":" (omissions)","2.11a":" (first act)","2.11b":" (object)","2.11w":" (limits)","2.11o":" (priority)","2.11g":" (absence)","2.11t":" (mode)","2.11s":" (focus)","2.12e":" (input)","2.12m":" (mind)","2.12v":" (exercise)","2.12w":" (contrast)","2.12r":" (report)","2.13u":" (production)","2.13a":" (kinds)","2.13d":" (presence)","2.13o":" (profiles)","2.13w":" (tied)","2.13b":" (sensation)","2.13v":" (variation)","2.13j":" (joint)","2.13e":" (effects)","2.13t":" (trace)","2.13r":" (report)","2.14c":" (family)","1.8h":" (independent)","1.12l":" (survival)","1.12f":" (pieces)","1.13c":" (corollary)","1.12p":" (cover)","1.12u":" (link)","1.13m":" (modes)","1.8i":" (independence)","1.8d":" (degrees)","1.12d":" (dilemma)","1.12c":" (conception)","1.12j":" (joint)","1.12t":" (examples)","1.13d":" (dilemma)","1.13p":" (partition)","1.13s":" (scholium)","1.13t":" (examples)","1.8k":" (kind)","1.8s":" (scholium 1)","1.8r":" (rival)","1.8p":" (possibility)","1.8w":" (one world)","1.8b":" (boundary)","1.8t":" (countermodels)","1.8c":" (converse)","1.8e":" (extent)","1.8m":" (size)","1.8a":" (perception)","1.8x":" (expression)","4.56g":" (interval)","4.57h":" (choice)","4.55t":" (ceiling)","4.56t":" (middle)","4.55r":" (rank)","4.55e":" (levels)","4.55g":" (gaps)","4.55p":" (privation)","4.55c":" (comparison)","4.55s":" (bound)","4.56a":" (activity)","4.56d":" (disclosure)","4.56l":" (minimum)","4.56s":" (budget)","4.57f":" (selection)","4.57v":" (backing)","4.57s":" (score)","4.57m":" (mean)","3.57q":" (degree)","4.33c":" (cue)","3.51r":" (histories)","3.56b":" (cue)","3.56j":" (joy)","3.56a":" (effect)","3.56p":" (joint)","3.56d":" (desire)","3.56v":" (awareness)","3.56m":" (intensity)","3.56t":" (rules)","3.56s":" (decoder)","3.57p":" (pooled)","3.57c":" (ideas)","3.57m":" (amount)","3.57d":" (settings)","3.57f":" (finite)","3.57n":" (intensity)","3.57s":" (factor)","4.33n":" (intensity)","4.33s":" (example)","3.53f":" (first)","3.53b":" (capacity)","3.53s":" (scale)","3.54p":" (positive)","3.54s":" (policy)","3.55l":" (lost act)","3.55b":" (balance)","3.55m":" (movement)","3.55r":" (report)","3.55s":" (shortfall)","3.58e":" (effect)","3.58s":" (example)","3.59e":" (effects)","3.59a":" (active)","3.59o":" (origin)","3.59t":" (task)","3.59s":" (classification)","4.53h":" (humility)","4.53s":" (error)","3.50o":" (outcomes)","3.50e":" (evidence)","3.50c":" (companion)","3.50s":" (association)","3.51b":" (movement)","3.51g":" (gain)","3.51s":" (example)","3.52f":" (features)","3.52r":" (release)","3.52s":" (bonus)","4.47v":" (value)","4.47t":" (turn)","4.47i":" (image)","4.47p":" (prospect)","4.47s":" (scale)","3.19g":" (cost)","3.42e":" (effort)","3.42v":" (evidence)","3.42r":" (refinement)","3.42i":" (motive)","3.42t":" (intention)","3.42p":" (praise)","3.42d":" (silence)","3.42c":" (credit)","3.40p":" (split)","3.40m":" (signs)","3.40a":" (sources)","3.41a":" (sources)","3.41r":" (meeting)","3.39a":" (aim)","3.39f":" (fear)","3.39u":" (units)","3.39s":" (scale)","3.39n":" (net)","4.18h":" (help)","3.38e":" (endpoint)","3.38g":" (aims)","3.38r":" (survival)","3.38a":" (blame)","3.37d":" (acts)","3.37w":" (steps)","3.37s":" (scale)","4.18f":" (final)","4.18s":" (stimulus)","3.36d":" (dates)","3.36m":" (memory)","3.36o":" (once)","3.36c":" (cues)","3.36p":" (plans)","3.36b":" (assumption)","3.31d":" (desire)","3.31s":" (scale)","3.35p":" (pursuit)","3.35s":" (scale)","5.20s":" (scale)","5.20l":" (letter)","3.21s":" (scale)","3.22s":" (scale)","3.23s":" (scale)","3.24s":" (scale)","3.25s":" (scale)","3.26s":" (scale)","3.21c":" (comparison)","3.21f":" (finite)","3.23c":" (comparison)","3.23f":" (finite)","3.23q":" (precision)", "3.38s":" (scale)","3.38c":" (comparison)","3.43j":" (projects)","3.43p":" (possibility)","3.43a":" (scale)","3.44r":" (relief)","3.44g":" (recovery)","3.44n":" (necessity)","3.43s":" (addition)","3.43m":" (memory)","3.43e":" (erasure)","3.44s":" (addition)","3.44c":" (credit)","4.46s":" (balance)","4.46r":" (reception)", "3.34c":" (comparison)", "3.19s":" (scale)", "3.20s":" (scale)", "3.34s":" (scale)", "3.42s":" (shortfall)", "3.42l":" (love)", "3.42h":" (honor)", "3.11s":" (offset)", "3.27s":" (addition)", "3.30s":" (scale)", "3.40s":" (scale)", "3.41s":" (scale)", "3.16d":" (background)","3.45v":" (views)","3.45b":" (thresholds)","3.45f":" (filter)","3.46a":" (ambiguity)","3.46b":" (background)","3.46h":" (hostility)","3.46r":" (recognition)","3.46s":" (label)","3.47r":" (memory)","3.47m":" (comparison)","3.47a":" (combination)","3.49d":" (shares)","3.49t":" (threshold)","3.45s":" (source)", "3.47s":" (addition)", "4.34s":" (choices)", "4.58s":" (benefit)", "4.71s":" (autonomy)", "3.48s":" (scale)", "3.49s":" (scale)", "5.5s":" (ranking)", "5.6s":" (budget)", "2.48a":" (absence)","2.48r":" (dated)", "2.49d":" (verdict)", "2.49a":" (answer)","2.49u":" (unique)","2.49i":" (identity)", "2.49h":" (horse)", "2.49t":" (triangle)", "2.49p":" (pairs)", "2.42e":" (explanation)", "1.26e":" (event)","1.26a":" (suppliers)","1.28o":" (origins)","1.27s":" (silence)","1.27c":" (complete cause)","1.27u":" (sharpness)","1.27d":" (alternatives)","1.25d":" (demonstration)","1.25g":" (generation)","1.25m":" (mediation)","1.25c":" (composition)","1.25l":" (source)","1.25s":" (response)", "2.42v":" (verdict)", "2.41r":" (report)", "2.42m":" (merchant)", "2.42t":" (tests)", "2.11p":" (alone)", "2.34c":" (transfer)", "2.34r":" (report)", "2.34g":" (grounds)", "2.35r":" (report)", "2.35a":" (finite)", "4.1s":" (self)", "4.1i":" (sun)", "1.33o":" (observations)", "2.11f":" (given)", "2.11i":" (intellect)", "2.11j":" (joint)", "3.1p":" (alone)", "3.1s":" (others)", "4.2r":" (report)", "3.1r":" (report)", "3.1a":" (action)", "3.3r":" (report)", "3.3p":" (passion)", "4.2c":" (cause)", "4.23r":" (report)", "4.23v":" (virtue)", "5.3r":" (report)", "2.21p":" (presence)", "2.21r":" (reflection)", "5.3l":" (loss)", "5.3m":" (degree)", "5.3a":" (adequacy)", "3.16c":" (contrast)", "3.17n":" (net)", "5.2r":" (recall)", "5.2e":" (exclusive)", "2.16p":" (perception)","2.16j":" (contact)","2.16x":" (three inputs)","2.17s":" (absence)","2.17i":" (distinctions)","2.17x":" (exchange)","2.17h":" (history)","2.17b":" (causal chain)","2.17u":" (every visitor)", "2.7e":" (edges)", "2.7f":" (forward)", "2.7l":" (local)", "2.8c":" (calendar)","2.8d":" (dates)", "2.32c":" (canonical)", "2.33c":" (canonical)", "3.28o":" (opposite)", "5.10p":" (images)", "5.10b":" (body)", "1.16c":" (coverage)", "2.6e":" (exclusion)", "3.2a":" (roles)", "1.9c":" (count)", "1.10s":" (alone)", "1.10a":" (inheritance)", "2.1g":" (given)", "2.2g":" (given)", "2.6c":" (closure)", "2.5c":" (closure)", "1.2p":" (primitive)", "1.5n":" (number)", "1.7r":" (rules)", "1.11a":" (absence)", "1.14n":" (number)","1.14g":" (independence)", "1.5w":" (profile)", "1.6c":" cor.", "1.33h":" (total)","1.33a":" (source)","1.33c":" (complete)","1.33d":" (dates)","1.33u":" (suppliers)","1.33g":" (gap)","1.33p":" (local)", "1.34p":" (profiles)","1.34t":" (source)","1.34s":" (loop)","1.34a":" (action)","1.34e":" (effects)", "1.35a":" (ability)","1.35h":" (histories)","1.35c":" (concept)","1.35r":" (exercise)","1.35u":" (range)","1.35f":" (closure)", "1.36e":" (events)","1.36o":" (observations)","1.36d":" (deletion)","1.36r":" (routes)","1.36t":" (reductions)", "2.30d":" (one date)","2.30i":" (ideas)","2.30f":" (past)","2.30g":" (governed acts)","2.30b":" (calendars)","2.31b":" (comparison)", "2.30c":" (contact)", "2.31g":" (fixed perceptions)","2.31c":" (contact)", "3.4t":" (path)", "3.4p":" (preservation)", "3.5p":" (transfer)", "3.6s":" (structural)", "3.6a":" (move)", "3.7n":" (names)", "3.7a":" (acts)", "3.8d":" (dates)", "3.8i":" (steps)", "3.9w":" (varying)", "3.9r":" (reflection)", "4.3n":" (scale)", "4.4n":" (shield)", "4.5r":" (gap)", "4.5d":" (decay)", "4.6d":" (strength)", "4.15r":" (repetition)", "5.23l":" (lives)", "5.36a":" (acts)","5.24g":" (all topics)","5.24e":" (exercise)","5.24n":" (count)"};
const label = id => roman[part(id)-1] + "." + base(id).split(".")[1] + (suffixes[id] || "");
const title = id => routes.get(id)?.title || statements.get(base(id)).english;
let current = "1.14";
let formal = true;
let proofMode = false;
const storageKey = "ethica.edition.v1";
const offline = location.protocol === "file:";
const primaryOnly = () => proofMode && byId("primaryOnly").checked;

function restore() {
  if (!offline) return;
  try {
    const state = JSON.parse(localStorage.getItem(storageKey));
    if (state && routes.has(state.id)) {
      current = state.id;
      formal = state.formal === true;
      proofMode = formal && state.proofMode === true;
      byId("primaryOnly").checked = state.primaryOnly === true;
      const valid = new Set(readings.flatMap(row => row.assumptions));
      for (const name of state.disabled) if (valid.has(name)) disabled.add(name);
    }
  } catch {}
  const requested = location.hash.slice(1);
  if (routes.has(requested)) current = formal && !primaryOnly() ? requested : base(requested);
}

function make(tag, text, className) {
  const element = document.createElement(tag);
  if (text) element.textContent = text;
  if (className) element.className = className;
  return element;
}

function button(text, action, selected) {
  const element = make("button", text);
  element.onclick = action;
  if (selected !== undefined) element.setAttribute("aria-pressed", selected);
  return element;
}

// A use of a conditional theorem can itself supply its argument.
// Compute the free premises per route so a discharge on one branch
// never cancels an independent requirement on a sibling branch.
const requirements = new Map();
for (const row of readings) {
  const claims = new Set(row.assumptions);
  for (const dep of row.inputs) for (const name of requirements.get(dep)) claims.add(name);
  for (const name of Object.keys(row.supplied || {})) claims.delete(name);
  requirements.set(row.id, claims);
}

function missingPremises() {
  return new Map(readings.map(row => [row.id,
    new Set([...requirements.get(row.id)].filter(name => disabled.has(name)))]));
}

function visit(id, mode = formal, proofs = proofMode) {
  formal = mode && routes.has(id);
  proofMode = formal && proofs;
  current = formal && !primaryOnly() ? id : base(id);
  if (offline && location.hash) {
    try { history.replaceState(null, "", "#" + current); } catch {}
  }
  byId("search").value = "";
  render();
}

function choices() {
  const query = byId("search").value.trim().toLowerCase();
  const searchable = query && formal && !primaryOnly() ? readings : texts;
  const exact = searchable.find(row => query === row.id || query === label(row.id).toLowerCase());
  const rows = exact ? [exact] : searchable.filter(row => {
    if (!query) return part(row.id) === part(current);
    const fields = [row.id, label(row.id), title(row.id)];
    const statement = statements.get(row.id);
    if (statement) fields.push(statement.english, statement.latin);
    return fields
      .some(field => field.toLowerCase().includes(query));
  });
  const select = byId("choose");
  select.replaceChildren();
  if (query) select.add(new Option(rows.length + " matches · select to open", ""));
  for (const row of rows) select.add(new Option(label(row.id) + "  " + title(row.id), row.id));
  if (!query) select.value = base(current);
  return rows;
}

function drawLines() {
  const network = byId("network");
  const svg = network.querySelector("svg");
  const center = network.querySelector(".focus");
  if (!center) return;
  svg.replaceChildren();
  const bounds = network.getBoundingClientRect();
  const focus = center.getBoundingClientRect();
  for (const peer of network.querySelectorAll("button.node")) {
    const rect = peer.getBoundingClientRect();
    const [left, right] = rect.left < focus.left ? [rect, focus] : [focus, rect];
    const start = left.right - bounds.left;
    const end = right.left - bounds.left;
    const middle = (start + end) / 2;
    const first = left.top + left.height / 2 - bounds.top;
    const last = right.top + right.height / 2 - bounds.top;
    const path = document.createElementNS(svg.namespaceURI, "path");
    path.setAttribute("d", "M" + start + " " + first + " C" + middle + " " + first +
      " " + middle + " " + last + " " + end + " " + last);
    const blocked = peer.classList.contains("off") || center.classList.contains("off");
    path.setAttribute("stroke", blocked ? "var(--warn)" : "var(--green)");
    path.setAttribute("stroke-opacity", "0.6");
    if (blocked) path.setAttribute("stroke-dasharray", "3 3");
    path.setAttribute("fill", "none");
    svg.append(path);
  }
}

function connectionMap(source, inputs, missing) {
  if (!byId("overview").open) return;
  const outward = new Map([...source.keys()].map(id => [id, []]));
  for (const row of source.values()) {
    for (const id of inputs(row)) outward.get(id).push(row.id);
  }
  function reachable(next) {
    const seen = new Set([current]);
    for (const id of seen) for (const neighbor of next(id)) seen.add(neighbor);
    seen.delete(current);
    return seen;
  }
  const before = reachable(id => inputs(source.get(id)));
  const after = reachable(id => outward.get(id));
  const map = byId("map");
  const key = make("div", "", "row");
  key.append(make("span", "↑ " + before.size + " upstream", "before"),
    make("span", "↓ " + after.size + " downstream", "after"));
  if (formal && !proofMode && disabled.size) key.append(make("span", "× interrupted", "off"));
  map.replaceChildren(key);
  for (const [index, book] of titles.entries()) {
    const grid = make("div", "", "grid");
    map.append(make("h4", roman[index] + " · " + book), grid);
    for (const id of source.keys()) {
      if (part(id) !== index + 1) continue;
      const interrupted = formal && !proofMode && missing.get(id).size;
      const relation = before.has(id) ? "before" : after.has(id) ? "after" : "";
      const prefix = interrupted ? "×" : relation === "before" ? "↑" : relation ? "↓" : "";
      const cell = button(prefix + id.split(".")[1], () => visit(id), id === current);
      cell.title = label(id) + " · " + title(id);
      cell.setAttribute("aria-label", prefix + " " + cell.title);
      cell.className = interrupted ? "off" : relation;
      grid.append(cell);
    }
  }
}

function graph(missing) {
  const network = byId("network");
  network.replaceChildren(document.createElementNS("http://www.w3.org/2000/svg", "svg"));
  const source = formal && !primaryOnly() ? routes : statements;
  const inputs = row => primaryOnly() ? row.audit.inputs :
    proofMode ? proofInputs.get(row.id) : formal ? row.inputs : row.cites;
  connectionMap(source, inputs, missing);
  const downstream = [...source.values()].filter(row => inputs(row).includes(current));
  const groups = [inputs(source.get(current)), [current], downstream.map(row => row.id)];
  const headings = proofMode ? ["Calls", "Proofs", "Called by"] :
    formal ? ["Uses", "Reading", "Used by"] : ["Cites", "Claim", "Cited by"];
  groups.forEach((ids, index) => {
    const column = make("div", "", "column");
    const nodes = make("div", "", "nodes");
    column.append(make("span", headings[index]), nodes);
    if (!ids.length) nodes.append(make("div", "None indexed", "empty"));
    for (const id of ids) {
      const focus = id === current;
      const node = focus ? make("div", "", "node focus") : button("", () => visit(id));
      node.classList.add("node");
      const blocked = formal && !proofMode && missing.get(id).size > 0;
      if (blocked) node.classList.add("off");
      node.append(make("strong", label(id) + (blocked ? " ×" : "")), make("span", title(id)));
      if (primaryOnly()) {
        const a = statements.get(id).audit;
        node.append(make("small", a.status + " · " + a.layer + " · " + a.hypotheses + " hypotheses"));
      }
      node.title = statements.get(base(id)).english;
      nodes.append(node);
    }
    network.append(column);
  });
  drawLines();
}

function analysis(missing) {
  const panel = byId("analysis");
  panel.replaceChildren();
  const variants = readings.filter(row => base(row.id) === base(current));
  if (!formal || (variants.length > 1 && !primaryOnly())) {
    const links = make("div", "", "row");
    for (const row of variants) links.append(button(label(row.id) + " · " + row.title,
      () => visit(row.id, true), formal && current === row.id));
    panel.append(links);
  }
  if (!formal) return;
  const row = routes.get(current);
  const gaps = missing.get(current);
  const audit = statements.get(base(current)).audit;
  panel.append(make("h3", row.title), make("p", primaryOnly() ? audit.note : row.note));
  const details = make("details");
  details.append(make("summary", "Lean statements and logical axioms"));
  for (const name of primaryOnly() ? [audit.primary] : row.results.filter(n => proofMode || n !== audit.primary)) {
    const used = calls[name];
    const references = used.length ? "\n\nCalls in this edition\n" + used.join("\n") : "";
    details.append(make("pre", signatures[name] + references));
  }
  if (proofMode) {
    details.open = true;
    panel.append(details);
    return;
  }
  const all = requirements.get(current);
  for (const [claim, lemma] of Object.entries(routes.get(current).supplied || {})) {
    panel.append(make("p", "Supplied here by " + lemma + " — " + claim + "."));
  }
  const status = make("p", gaps.size ? gaps.size + (gaps.size === 1 ? " premise is off." : " premises are off.") :
    all.size ? "All listed premises for this route are enabled." : "No adjustable premises for this reading.", gaps.size ? "off" : "");
  status.setAttribute("role", "status");
  panel.append(status);
  for (const name of all) {
    const control = make("input");
    control.type = "checkbox";
    control.checked = !disabled.has(name);
    control.onchange = () => {
      if (control.checked) disabled.delete(name);
      else disabled.add(name);
      render();
      panel.querySelectorAll("input")[Array.from(all).indexOf(name)].focus({preventScroll:true});
    };
    const line = make("label");
    line.append(control, document.createTextNode(name));
    panel.append(line);
  }
  const affected = readings.filter(item => missing.get(item.id).size);
  if (affected.length) {
    const links = make("div", "", "row");
    links.append(make("span", "Interrupted routes"));
    for (const item of affected) links.append(button(label(item.id), () => visit(item.id)));
    panel.append(links);
  }
  panel.append(details);
}

// An isolated comparison for the primary arguments. Premise switches in
// the reading graph remain independent of the selected experiment.
const experiment = byId("experiment");
for (const trial of trials) experiment.add(new Option(trial.title, trial.key));
function compareRoutes() {
  const panel = byId("commitments");
  panel.hidden = part(current) > 2;
  if (panel.hidden || !panel.open) return;
  const trial = trials.find(t => t.key === experiment.value);
  const count = Object.keys(trial.affected).length;
  const primary = texts.filter(row => part(row.id) <= 2);
  byId("experimentNote").textContent = trial.note;
  byId("experimentCount").textContent =
    count + " interrupted · " + (primary.length - count) + " remaining";
  const selected = base(current);
  const map = byId("experimentMap");
  map.replaceChildren();
  for (const row of primary) {
    const id = row.id;
    const reasons = trial.affected[id];
    const node = button(label(id) + (reasons ? " ×" : ""), () => {
      visit(id, true, false);
      byId("audit").open = true;
      map.querySelector('[aria-pressed="true"]').focus({preventScroll:true});
    }, id === selected);
    if (reasons) node.classList.add("off");
    node.title = reasons ? reasons.join(" · ") : "Outside this test";
    map.append(node);
  }
  const why = trial.affected[selected];
  byId("experimentWhy").textContent = label(selected) + " · " +
    (why ? why.join(" · ") : "No dependency detected in this test.");
}
// Evidence follows the scoped I–II routes, independent of graph switches.
function showReview() {
  const panel = byId("review");
  panel.hidden = part(current) > 2;
  if (panel.hidden || !panel.open) return;
  const group = byId("reviewGroup").value;
  const local = byId("reviewLocal").checked;
  const target = base(current);
  const list = byId("reviewList");
  const previous = list.value;
  const matches = reviews.filter(item =>
    (!group || item.role === group || item.kind === group) &&
    (!local || item.targets.includes(target)));
  list.replaceChildren(...matches.map(item => new Option(item.id + " · " + item.claim, item.id)));
  if (matches.some(item => String(item.id) === previous)) list.value = previous;
  list.disabled = !matches.length;
  byId("reviewCount").textContent = matches.length + (local ? " on the route to " + label(target) : " in Parts I–II");
  showEvidence();
}

function showEvidence() {
  const box = byId("evidence");
  const item = reviews.find(r => r.id === Number(byId("reviewList").value));
  box.replaceChildren();
  if (!item) return;
  box.append(make("h3", item.claim), make("strong", [item.role, item.kind].filter(Boolean).join(" · ")),
    make("p", item.scope));
  if (item.note) box.append(make("p", item.note));
  const uses = make("div", "", "row");
  uses.append(make("span", "Introduced at"));
  for (const id of item.owners) uses.append(button(label(id), () => visit(id, true, false)));
  box.append(uses);
  if (item.proofs.length) {
    const statements = make("details");
    statements.append(make("summary", "Evidence in Lean · " + item.proofs.length));
    for (const name of item.proofs) statements.append(make("pre", signatures[name]));
    box.append(statements);
  }
}
byId("review").ontoggle = showReview;
byId("reviewGroup").onchange = showReview;
byId("reviewLocal").onchange = showReview;
byId("reviewList").onchange = showEvidence;

experiment.onchange = compareRoutes;
byId("commitments").ontoggle = compareRoutes;

function render() {
  if (offline) {
    try {
      localStorage.setItem(storageKey, JSON.stringify({id:current, formal, proofMode,
        primaryOnly:byId("primaryOnly").checked, disabled:[...disabled]}));
    } catch {}
  }
  const row = statements.get(base(current));
  const index = texts.indexOf(row);
  const missing = missingPremises();
  byId("books").replaceChildren(...titles.map((title, i) => {
    const tab = button(roman[i], () => visit((i + 1) + ".1"), i + 1 === part(current));
    tab.append(make("small", " · " + title));
    return tab;
  }));
  choices();
  byId("prev").disabled = index === 0;
  byId("next").disabled = index === texts.length - 1;
  byId("prev").onclick = () => visit(texts[index - 1].id);
  byId("next").onclick = () => visit(texts[index + 1].id);
  byId("place").textContent = "Part " + roman[part(current)-1] + " · Proposition " + row.id.split(".")[1];
  byId("statement").textContent = row.english;
  byId("latin").textContent = row.latin;
  byId("proof").textContent = row.proof;
  const audit = row.audit;
  const selected = formal && !primaryOnly() ? routes.get(current) : row;
  const layer = selected.id === row.id ? audit.layer : selected.layer;
  const cost = audit.hypotheses + " explicit hypotheses · " + audit.explicit + " explicit arguments";
  const layerBox = byId("modelLayer");
  layerBox.dataset.layer = layer;
  layerBox.replaceChildren(make("strong", "Model Layer · " + layer),
    make("span", selected.id === row.id ? cost : "Alternative reading · counts below apply to " + label(row.id)));
  const status = {derived:"Derived from stated foundations", conditional:"Conditional on extra premises",
    partial:"Partial result", open:"Open"};
  byId("audit").querySelector("summary").textContent =
    current === row.id ? "Proof audit · " + status[audit.status]
      : "Proof audit · Primary reading of " + label(row.id);
  const report = byId("audit").querySelector("div");
  report.replaceChildren(make("strong", label(row.id) + " · " + audit.layer),
    make("p", cost + ". Records count once. Their fields can impose additional conditions."),
    make("p", audit.note));
  if (audit.verdict) {
    report.prepend(make("p", "Textual verdict for " + label(row.id) + " · " + audit.verdict));
    if (audit.equivalence !== "—") {
      const detail = audit.equivalence === "Qualified"
        ? "With settled absence and the weaker input condition, the premise amounts to denying activity."
        : audit.equivalence === "Second clause"
          ? "Only the second clause is equivalent to the contrast premise."
          : "An added premise or combination of premises is equivalent to the conclusion under the other assumptions.";
      report.append(make("p", "Premise equivalence · " + detail));
    }
  }
  if (audit.groundSources.length > 1) {
    const detail = row.id === "4.34"
      ? "Participants identifies the audience frames with the shared action frame."
      : "Check whether the premises identify these frames or compare separate experiments.";
    report.append(make("p", "Ground occurs at " + audit.groundSources.join(", ") +
      ". These frame expressions differ before applying equality premises. " + detail, "groundReview"));
  }
  if (audit.reports.length) {
    const links = make("div", "", "row");
    links.append(make("span", "Report lemmas used by the target proof"));
    for (const id of audit.reports) {
      const link = button(label(id), () => {
        byId("primaryOnly").checked = false;
        visit(id, true, true);
      });
      link.title = routes.get(id).reportLemma;
      links.append(link);
    }
    report.append(links);
  }
  if (audit.primary) report.append(make("pre", signatures[audit.primary]));
  for (const name of audit.tests) report.append(make("pre", signatures[name]));
  byId("textMode").setAttribute("aria-pressed", !formal);
  byId("leanMode").setAttribute("aria-pressed", formal && !proofMode);
  byId("proofMode").setAttribute("aria-pressed", proofMode);
  byId("reset").disabled = !disabled.size;
  byId("focusFilter").hidden = !proofMode;
  byId("legend").textContent = primaryOnly()
    ? "References among the 259 target theorems, following project helpers until the next target. Each label describes how much of the proposition the theorem covers."
    : proofMode
    ? "Direct references between indexed Lean proofs, grouped by reading. Shared definitions and references within a reading are omitted from the graph."
    : formal
    ? "Uncheck a premise to trace its effect on the proposed arguments. This does not rerun Lean or disprove any claim."
    : "References detected in the first Latin proof. Notes and corollaries link to their parent proposition. Some allusions may be missed.";
  graph(missing);
  analysis(missing);
  compareRoutes();
  showReview();
}

byId("count").textContent = texts.length + " propositions · " + readings.length + " readings";
byId("choose").onchange = event => { if (event.target.value) visit(event.target.value); };
byId("search").oninput = choices;
byId("search").onkeydown = event => {
  if (event.key === "Enter") {
    const first = choices()[0];
    if (first) visit(first.id);
  }
};
byId("reset").onclick = () => { disabled.clear(); render(); };
byId("textMode").onclick = () => visit(base(current), false);
byId("leanMode").onclick = () => visit(current, true, false);
byId("proofMode").onclick = () => visit(current, true, true);
byId("primaryOnly").onchange = () => visit(current);
byId("overview").ontoggle = () => graph(missingPremises());
new ResizeObserver(drawLines).observe(byId("network"));
restore();
render();
