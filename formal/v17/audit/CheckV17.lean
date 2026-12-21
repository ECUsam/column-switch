import V17AbelPower
import V17Groups
import V17IndexCount
import V17KL
import V17LoadRows
import V17PathDefs
import V17RankCore
import V17Round
import V17RowMix
import V17Turn
import V17AbelLog
import V17Core
import V17Finish
import V17IndexPairs
import V17KLSplit
import V17LoadStep
import V17PathMass
import V17PathSort
import V17Rank
import V17Register
import V17RowAvg
import V17RowPivot
import V17Trim
import V17Abel
import V17IndexSum
import V17InstancesDef
import V17KLSlice
import V17LineBase
import V17Load
import V17PathCount
import V17RowDefs
import V17RowPair
import V17TiltBase
import V17Trace
import V17IndexCover
import V17Instances
import V17LineRow
import V17Local
import V17Order
import V17Path
import V17RowScore
import V17RowSlice
import V17Sum
import V17Tilt
import V17Index
import V17Line
import V17Prior
import V17Row
import V17RowCap
import V17Budget
import V17RowLog
import V17RowMass
import V17Walk
import V17Entropy
import V17RowModel
import V17Cost
import V17Final
import V17Setup
import V17Frozen
#print CST2.DualDocket.Result.bad
#print CST2.V16Menu.Menu
#print CST2.V16Menu.fired
#print CST2.V16Index.Index
#print CST2.V16Index.At
#print CST2.V16Binding.Bound
#print CST2.V16Binding.Bind
#print CST2.V16Parse.Input
#print CST2.V16Parse.Logs
#print CST2.V16Parse.Counts
#print CST2.V16Switch.Sheet
#print CST2.V16RankComplete.Blocks
#print CST2.V16RankRead.long
#print CST2.V16Lists.good
#print CST2.V16Theorem.wires
#print CST2.V16Theorem.setup
#print CST2.V16Concrete.connections
#print CST2.V16Concrete.linked
#print CST2.V16ListCost.residual
#print CST2.V16ListWords.cost
#print CST2.V17Core.Slice
#print CST2.V17Core.Model
#print CST2.V17Instances.mass
#print CST2.V17Instances.Cert
#print CST2.V17Budget.Line
#print CST2.V17Budget.Rem
#print CST2.V17Register.Table
#print CST2.V17Register.Request
#print CST2.V17Register.index
#print CST2.V17Register.Receipt
#print CST2.V17Register.Origin
#print CST2.V17Register.Source
#check CST2.V17Abel.positive
#check CST2.V17Abel.weight_log
#check CST2.V17Abel.power
#check CST2.V17Abel.pair
#check CST2.V17Abel.telescope
#check CST2.V17Abel.total
#check CST2.V17Groups.encode
#check CST2.V17Groups.size
#check CST2.V17Groups.exists_group
#check CST2.V17Groups.collect
#check CST2.V17Index.choose_bound
#check CST2.V17Index.pairs
#check CST2.V17Index.count
#check CST2.V17KL.lower_open
#check CST2.V17KL.lower_convex
#check CST2.V17KL.normalized
#check CST2.V17KL.smooth
#check CST2.V17KL.pay_mix
#check CST2.V17KL.total
#check CST2.V17KL.update
#check CST2.V17Load.mem_rows
#check CST2.V17Path.product_cons
#check CST2.V17RankCore.redraw
#check CST2.V17RankCore.payout
#check CST2.V17RankCore.step
#check CST2.V17RankCore.decrease
#check CST2.V17RankCore.dimension
#check CST2.V17Round.scale
#check CST2.V17Round.upper
#check CST2.V17Round.extra
#check CST2.V17Round.entropy
#check CST2.V17Row.different
#check CST2.V17Row.solve
#check CST2.V17Row.two
#check CST2.V17Row.mono
#check CST2.V17Row.one
#check CST2.V17Turn.same
#check CST2.V17Turn.prefix_eq
#check CST2.V17Abel.choose
#check CST2.V17Abel.scalar
#check CST2.V17Abel.logarithm
#check CST2.V17Core.indicator
#check CST2.V17Finish.vanish
#check CST2.V17Finish.balance
#check CST2.V17Finish.entropy
#check CST2.V17Index.endpoints
#check CST2.V17Index.distinct
#check CST2.V17Index.pair
#check CST2.V17Index.label
#check CST2.V17Index.possibilities
#check CST2.V17KL.tangent
#check CST2.V17KL.atom
#check CST2.V17KL.split
#check CST2.V17Load.layer_le
#check CST2.V17Load.positive
#check CST2.V17Load.single
#check CST2.V17Load.loss
#check CST2.V17Load.sum_loss
#check CST2.V17Load.one
#check CST2.V17Load.total
#check CST2.V17Path.expose
#check CST2.V17Path.unchanged
#check CST2.V17Path.positive_mass
#check CST2.V17Path.dominates
#check CST2.V17Path.expectation
#check CST2.V17Path.strict_sort
#check CST2.V17Path.ordered
#check CST2.V17Rank.invol
#check CST2.V17Rank.translated
#check CST2.V17Rank.distinct
#check CST2.V17Rank.test
#check CST2.V17Rank.small
#check CST2.V17Rank.prob_mono
#check CST2.V17Rank.fixed
#check CST2.V17Register.before
#check CST2.V17Register.recover
#check CST2.V17Register.roundReads
#check CST2.V17Register.turnReads
#check CST2.V17Register.linked
#check CST2.V17Register.connections
#check CST2.V17Row.indicator
#check CST2.V17Row.average_le
#check CST2.V17Row.avg_plus
#check CST2.V17Row.avg_pair
#check CST2.V17Row.avg_one
#check CST2.V17Row.prob_one
#check CST2.V17Row.blend
#check CST2.V17Row.vanish
#check CST2.V17Row.has_pivot
#check CST2.V17Row.others
#check CST2.V17Row.vanish_many
#check CST2.V17Row.at_pivot
#check CST2.V17Row.bad_basis
#check CST2.V17Trim.threshold
#check CST2.V17Trim.mono
#check CST2.V17Trim.limit
#check CST2.V17Abel.partial_sum
#check CST2.V17Abel.abel
#check CST2.V17Abel.weighted
#check CST2.V17Index.price
#check CST2.V17Index.series
#check CST2.V17Index.size
#check CST2.V17Instances.mono
#check CST2.V17Instances.apply_cert
#check CST2.V17Slice.positive
#check CST2.V17Slice.expectation
#check CST2.V17Slice.mass
#check CST2.V17Slice.mix_nonneg
#check CST2.V17Slice.counts
#check CST2.V17Slice.affine
#check CST2.V17Slice.slice
#check CST2.V17Line.member
#check CST2.V17Line.matches_hit
#check CST2.V17Line.unique_rep
#check CST2.V17Line.positive
#check CST2.V17Line.nonnegative
#check CST2.V17Line.zero
#check CST2.V17Line.cap
#check CST2.V17Line.log_pair
#check CST2.V17Line.gain
#check CST2.V17Line.fee_nonneg
#check CST2.V17Load.first_height
#check CST2.V17Load.recurrence
#check CST2.V17Load.short
#check CST2.V17Load.long
#check CST2.V17Load.projected
#check CST2.V17Path.count
#check CST2.V17Path.belongs
#check CST2.V17Row.fee_nn
#check CST2.V17Row.mixed_sub
#check CST2.V17Row.pair
#check CST2.V17Tilt.gibbs
#check CST2.V17Tilt.unfold_pair
#check CST2.V17Tilt.total
#check CST2.V17Tilt.tensor
#check CST2.V17Trace.pre_zero
#check CST2.V17Trace.pre_succ
#check CST2.V17Trace.logAt_eq
#check CST2.V17Trace.append
#check CST2.V17Trace.trace
#check CST2.V17Trace.prefix_bound
#check CST2.V17Index.union
#check CST2.V17Index.all
#check CST2.V17Instances.filtered
#check CST2.V17Instances.touched
#check CST2.V17Instances.mass_eq
#check CST2.V17Instances.lines
#check CST2.V17Instances.remainder
#check CST2.V17Line.atom_nonneg
#check CST2.V17Line.major
#check CST2.V17Line.exchange
#check CST2.V17Line.center
#check CST2.V17Line.per_pair
#check CST2.V17Line.budget
#check CST2.V17Line.row
#check CST2.V17Local.convert_bound
#check CST2.V17Local.reverse_bound
#check CST2.V17Local.mean_score
#check CST2.V17Local.local_mix
#check CST2.V17Local.update
#check CST2.V17Order.get
#check CST2.V17Order.len
#check CST2.V17Order.label
#check CST2.V17Order.mass
#check CST2.V17Order.decreasing
#check CST2.V17Order.reindex
#check CST2.V17Order.all
#check CST2.V17Order.fee
#check CST2.V17Path.union_price
#check CST2.V17Path.markov
#check CST2.V17Path.layer
#check CST2.V17Path.simultaneous
#check CST2.V17Row.hit_iff
#check CST2.V17Row.price
#check CST2.V17Row.rank_two
#check CST2.V17Row.span
#check CST2.V17Row.single
#check CST2.V17Row.cap_line
#check CST2.V17Row.small
#check CST2.V17Row.coincidence
#check CST2.V17Sum.accumulate
#check CST2.V17Tilt.two
#check CST2.V17Tilt.three
#check CST2.V17Index.projected
#check CST2.V17Line.step
#check CST2.V17Prior.nonpos
#check CST2.V17Prior.initial
#check CST2.V17Prior.step
#check CST2.V17Row.positive
#check CST2.V17Row.upper
#check CST2.V17Row.unital
#check CST2.V17Row.vanishing
#check CST2.V17Row.triple
#check CST2.V17Row.integrate
#check CST2.V17Row.estimate
#check CST2.V17Budget.one_tail
#check CST2.V17Budget.sharp
#check CST2.V17Budget.cost
#check CST2.V17Row.rounding
#check CST2.V17Row.same_of_flat
#check CST2.V17Row.lower
#check CST2.V17Row.wnn
#check CST2.V17Row.znn
#check CST2.V17Row.mass
#check CST2.V17Row.prior_bound
#check CST2.V17Row.row_bound
#check CST2.V17Walk.counts
#check CST2.V17Walk.total
#check CST2.V17Walk.ordered_bound
#check CST2.V17Walk.monotone
#check CST2.V17Walk.price
#check CST2.V17Walk.all_centers
#check CST2.V17Walk.failure
#check CST2.V17Walk.uniform
#check CST2.V17Row.monotone_weight
#check CST2.V17Row.step
#check CST2.V17Cost.size
#check CST2.V17Cost.line
#check CST2.V17Cost.rem
#check CST2.V17Cost.sharp
#check CST2.V17Cost.cost
#check CST2.V17Final.paper
#check CST2.V17Final.indexed
#check CST2.V17Setup.physical
#check CST2.V17Setup.combined
#check CST2.V17Setup.rounded
#check CST2.V17Frozen.paper
#check CST2.V17Frozen.indexed
#eval IO.println "V17-AXIOMS"
#print axioms CST2.V17Abel.positive
#print axioms CST2.V17Abel.weight_log
#print axioms CST2.V17Abel.power
#print axioms CST2.V17Abel.pair
#print axioms CST2.V17Abel.telescope
#print axioms CST2.V17Abel.total
#print axioms CST2.V17Groups.encode
#print axioms CST2.V17Groups.size
#print axioms CST2.V17Groups.exists_group
#print axioms CST2.V17Groups.collect
#print axioms CST2.V17Index.choose_bound
#print axioms CST2.V17Index.pairs
#print axioms CST2.V17Index.count
#print axioms CST2.V17KL.lower_open
#print axioms CST2.V17KL.lower_convex
#print axioms CST2.V17KL.normalized
#print axioms CST2.V17KL.smooth
#print axioms CST2.V17KL.pay_mix
#print axioms CST2.V17KL.total
#print axioms CST2.V17KL.update
#print axioms CST2.V17Load.mem_rows
#print axioms CST2.V17Path.product_cons
#print axioms CST2.V17RankCore.redraw
#print axioms CST2.V17RankCore.payout
#print axioms CST2.V17RankCore.step
#print axioms CST2.V17RankCore.decrease
#print axioms CST2.V17RankCore.dimension
#print axioms CST2.V17Round.scale
#print axioms CST2.V17Round.upper
#print axioms CST2.V17Round.extra
#print axioms CST2.V17Round.entropy
#print axioms CST2.V17Row.different
#print axioms CST2.V17Row.solve
#print axioms CST2.V17Row.two
#print axioms CST2.V17Row.mono
#print axioms CST2.V17Row.one
#print axioms CST2.V17Turn.same
#print axioms CST2.V17Turn.prefix_eq
#print axioms CST2.V17Abel.choose
#print axioms CST2.V17Abel.scalar
#print axioms CST2.V17Abel.logarithm
#print axioms CST2.V17Core.indicator
#print axioms CST2.V17Finish.vanish
#print axioms CST2.V17Finish.balance
#print axioms CST2.V17Finish.entropy
#print axioms CST2.V17Index.endpoints
#print axioms CST2.V17Index.distinct
#print axioms CST2.V17Index.pair
#print axioms CST2.V17Index.label
#print axioms CST2.V17Index.possibilities
#print axioms CST2.V17KL.tangent
#print axioms CST2.V17KL.atom
#print axioms CST2.V17KL.split
#print axioms CST2.V17Load.layer_le
#print axioms CST2.V17Load.positive
#print axioms CST2.V17Load.single
#print axioms CST2.V17Load.loss
#print axioms CST2.V17Load.sum_loss
#print axioms CST2.V17Load.one
#print axioms CST2.V17Load.total
#print axioms CST2.V17Path.expose
#print axioms CST2.V17Path.unchanged
#print axioms CST2.V17Path.positive_mass
#print axioms CST2.V17Path.dominates
#print axioms CST2.V17Path.expectation
#print axioms CST2.V17Path.strict_sort
#print axioms CST2.V17Path.ordered
#print axioms CST2.V17Rank.invol
#print axioms CST2.V17Rank.translated
#print axioms CST2.V17Rank.distinct
#print axioms CST2.V17Rank.test
#print axioms CST2.V17Rank.small
#print axioms CST2.V17Rank.prob_mono
#print axioms CST2.V17Rank.fixed
#print axioms CST2.V17Register.before
#print axioms CST2.V17Register.recover
#print axioms CST2.V17Register.roundReads
#print axioms CST2.V17Register.turnReads
#print axioms CST2.V17Register.linked
#print axioms CST2.V17Register.connections
#print axioms CST2.V17Row.indicator
#print axioms CST2.V17Row.average_le
#print axioms CST2.V17Row.avg_plus
#print axioms CST2.V17Row.avg_pair
#print axioms CST2.V17Row.avg_one
#print axioms CST2.V17Row.prob_one
#print axioms CST2.V17Row.blend
#print axioms CST2.V17Row.vanish
#print axioms CST2.V17Row.has_pivot
#print axioms CST2.V17Row.others
#print axioms CST2.V17Row.vanish_many
#print axioms CST2.V17Row.at_pivot
#print axioms CST2.V17Row.bad_basis
#print axioms CST2.V17Trim.threshold
#print axioms CST2.V17Trim.mono
#print axioms CST2.V17Trim.limit
#print axioms CST2.V17Abel.partial_sum
#print axioms CST2.V17Abel.abel
#print axioms CST2.V17Abel.weighted
#print axioms CST2.V17Index.price
#print axioms CST2.V17Index.series
#print axioms CST2.V17Index.size
#print axioms CST2.V17Instances.mono
#print axioms CST2.V17Instances.apply_cert
#print axioms CST2.V17Slice.positive
#print axioms CST2.V17Slice.expectation
#print axioms CST2.V17Slice.mass
#print axioms CST2.V17Slice.mix_nonneg
#print axioms CST2.V17Slice.counts
#print axioms CST2.V17Slice.affine
#print axioms CST2.V17Slice.slice
#print axioms CST2.V17Line.member
#print axioms CST2.V17Line.matches_hit
#print axioms CST2.V17Line.unique_rep
#print axioms CST2.V17Line.positive
#print axioms CST2.V17Line.nonnegative
#print axioms CST2.V17Line.zero
#print axioms CST2.V17Line.cap
#print axioms CST2.V17Line.log_pair
#print axioms CST2.V17Line.gain
#print axioms CST2.V17Line.fee_nonneg
#print axioms CST2.V17Load.first_height
#print axioms CST2.V17Load.recurrence
#print axioms CST2.V17Load.short
#print axioms CST2.V17Load.long
#print axioms CST2.V17Load.projected
#print axioms CST2.V17Path.count
#print axioms CST2.V17Path.belongs
#print axioms CST2.V17Row.fee_nn
#print axioms CST2.V17Row.mixed_sub
#print axioms CST2.V17Row.pair
#print axioms CST2.V17Tilt.gibbs
#print axioms CST2.V17Tilt.unfold_pair
#print axioms CST2.V17Tilt.total
#print axioms CST2.V17Tilt.tensor
#print axioms CST2.V17Trace.pre_zero
#print axioms CST2.V17Trace.pre_succ
#print axioms CST2.V17Trace.logAt_eq
#print axioms CST2.V17Trace.append
#print axioms CST2.V17Trace.trace
#print axioms CST2.V17Trace.prefix_bound
#print axioms CST2.V17Index.union
#print axioms CST2.V17Index.all
#print axioms CST2.V17Instances.filtered
#print axioms CST2.V17Instances.touched
#print axioms CST2.V17Instances.mass_eq
#print axioms CST2.V17Instances.lines
#print axioms CST2.V17Instances.remainder
#print axioms CST2.V17Line.atom_nonneg
#print axioms CST2.V17Line.major
#print axioms CST2.V17Line.exchange
#print axioms CST2.V17Line.center
#print axioms CST2.V17Line.per_pair
#print axioms CST2.V17Line.budget
#print axioms CST2.V17Line.row
#print axioms CST2.V17Local.convert_bound
#print axioms CST2.V17Local.reverse_bound
#print axioms CST2.V17Local.mean_score
#print axioms CST2.V17Local.local_mix
#print axioms CST2.V17Local.update
#print axioms CST2.V17Order.get
#print axioms CST2.V17Order.len
#print axioms CST2.V17Order.label
#print axioms CST2.V17Order.mass
#print axioms CST2.V17Order.decreasing
#print axioms CST2.V17Order.reindex
#print axioms CST2.V17Order.all
#print axioms CST2.V17Order.fee
#print axioms CST2.V17Path.union_price
#print axioms CST2.V17Path.markov
#print axioms CST2.V17Path.layer
#print axioms CST2.V17Path.simultaneous
#print axioms CST2.V17Row.hit_iff
#print axioms CST2.V17Row.price
#print axioms CST2.V17Row.rank_two
#print axioms CST2.V17Row.span
#print axioms CST2.V17Row.single
#print axioms CST2.V17Row.cap_line
#print axioms CST2.V17Row.small
#print axioms CST2.V17Row.coincidence
#print axioms CST2.V17Sum.accumulate
#print axioms CST2.V17Tilt.two
#print axioms CST2.V17Tilt.three
#print axioms CST2.V17Index.projected
#print axioms CST2.V17Line.step
#print axioms CST2.V17Prior.nonpos
#print axioms CST2.V17Prior.initial
#print axioms CST2.V17Prior.step
#print axioms CST2.V17Row.positive
#print axioms CST2.V17Row.upper
#print axioms CST2.V17Row.unital
#print axioms CST2.V17Row.vanishing
#print axioms CST2.V17Row.triple
#print axioms CST2.V17Row.integrate
#print axioms CST2.V17Row.estimate
#print axioms CST2.V17Budget.one_tail
#print axioms CST2.V17Budget.sharp
#print axioms CST2.V17Budget.cost
#print axioms CST2.V17Row.rounding
#print axioms CST2.V17Row.same_of_flat
#print axioms CST2.V17Row.lower
#print axioms CST2.V17Row.wnn
#print axioms CST2.V17Row.znn
#print axioms CST2.V17Row.mass
#print axioms CST2.V17Row.prior_bound
#print axioms CST2.V17Row.row_bound
#print axioms CST2.V17Walk.counts
#print axioms CST2.V17Walk.total
#print axioms CST2.V17Walk.ordered_bound
#print axioms CST2.V17Walk.monotone
#print axioms CST2.V17Walk.price
#print axioms CST2.V17Walk.all_centers
#print axioms CST2.V17Walk.failure
#print axioms CST2.V17Walk.uniform
#print axioms CST2.V17Row.monotone_weight
#print axioms CST2.V17Row.step
#print axioms CST2.V17Cost.size
#print axioms CST2.V17Cost.line
#print axioms CST2.V17Cost.rem
#print axioms CST2.V17Cost.sharp
#print axioms CST2.V17Cost.cost
#print axioms CST2.V17Final.paper
#print axioms CST2.V17Final.indexed
#print axioms CST2.V17Setup.physical
#print axioms CST2.V17Setup.combined
#print axioms CST2.V17Setup.rounded
#print axioms CST2.V17Frozen.paper
#print axioms CST2.V17Frozen.indexed
