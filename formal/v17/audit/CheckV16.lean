import V16CutRate
import V16Head
import V16ParseSplit
import V16Races
import V16Rank
import V16Read
import V16Schedule
import V16SwitchRate
import V16TailDigits
import V16TailRate
import V16Transport
import V16Menu
import V16ParseBlock
import V16RankOctet
import V16SwitchSheet
import V16TailRow
import V16TailTransfer
import V16Zero
import V16Index
import V16Lists
import V16ParseHead
import V16RankTapes
import V16Switch
import V16SwitchFirst
import V16SwitchLink
import V16TailTap
import V16Ends
import V16ParseWire
import V16Sharing
import V16SwitchMenu
import V16SwitchNext
import V16Tail
import V16ParseItems
import V16RankSetup
import V16SwitchBuild
import V16TailWords
import V16ListCost
import V16Parse
import V16TailShape
import V16TailSplit
import V16ParseView
import V16RankOutput
import V16TailCut
import V16Binding
import V16RankComplete
import V16ListWords
import V16RankRead
import V16Theorem
import V16ParseZeros
import V16RankCapped
import V16Hybrid
import V16RankListed
import V16Loss
import V16Concrete
import V16Connect
import V16Final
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
#check CST2.V16CutRate.nonneg
#check CST2.V16CutRate.short
#check CST2.V16CutRate.index
#check CST2.V16CutRate.step
#check CST2.V16CutRate.fee
#check CST2.V16Head.card
#check CST2.V16Head.small
#check CST2.V16Head.subset_prob
#check CST2.V16Head.covers
#check CST2.V16Parse.split_weight
#check CST2.V16Races.hits
#check CST2.V16Races.family
#check CST2.V16Rank.row
#check CST2.V16Rank.lift_dist
#check CST2.V16Rank.injective
#check CST2.V16Rank.combine
#check CST2.V16Read.uniform
#check CST2.V16Read.product_amount
#check CST2.V16Read.single_amount
#check CST2.V16Read.empty_amount
#check CST2.V16Read.paid_product
#check CST2.V16Read.paid_single
#check CST2.V16Read.paid_empty
#check CST2.V16Schedule.max_cases
#check CST2.V16Schedule.beta_mem
#check CST2.V16Schedule.active_key
#check CST2.V16Schedule.accepted
#check CST2.V16Schedule.guessed
#check CST2.V16Schedule.unseen_gate
#check CST2.V16Schedule.unseen_work
#check CST2.V16Schedule.invalid_receipt
#check CST2.V16Schedule.remaining
#check CST2.V16Schedule.transfer
#check CST2.V16Schedule.tariff
#check CST2.V16Schedule.audit_path
#check CST2.V16Switch.gates
#check CST2.V16Switch.cap_rows
#check CST2.V16Switch.paid
#check CST2.V16Switch.original
#check CST2.V16Switch.init
#check CST2.V16TailDigits.injective
#check CST2.V16TailDigits.value
#check CST2.V16Tail.rate_eq
#check CST2.V16Transport.map_fiber
#check CST2.V16Transport.avg_pull
#check CST2.V16Transport.bound
#check CST2.V16Transport.guess
#check CST2.V16Transport.audit_path
#check CST2.V16Transport.audit_hist
#check CST2.V16Menu.unchanged
#check CST2.V16Menu.one
#check CST2.V16Menu.used
#check CST2.V16Menu.record
#check CST2.V16Menu.cover
#check CST2.V16Parse.readBack_pack
#check CST2.V16Parse.octets
#check CST2.V16Parse.lookup
#check CST2.V16RankOctet.inject
#check CST2.V16RankOctet.agree
#check CST2.V16RankOctet.listed
#check CST2.V16Switch.parents
#check CST2.V16Switch.shape
#check CST2.V16Switch.nonzero
#check CST2.V16Switch.prefixes
#check CST2.V16Switch.sync
#check CST2.V16Tail.encode
#check CST2.V16TailTransfer.all_rows
#check CST2.V16TailTransfer.completed_table
#check CST2.V16TailTransfer.atom
#check CST2.V16Zero.coefficient
#check CST2.V16Zero.count
#check CST2.V16Zero.inflate
#check CST2.V16Zero.budget
#check CST2.V16Zero.check
#check CST2.V16Zero.sharp
#check CST2.V16Zero.both
#check CST2.V16Index.positive
#check CST2.V16Index.nonneg
#check CST2.V16Index.reads
#check CST2.V16Index.charge
#check CST2.V16Lists.score
#check CST2.V16Lists.first
#check CST2.V16Lists.second
#check CST2.V16Lists.inputs
#check CST2.V16Lists.simultaneous
#check CST2.V16Lists.domains
#check CST2.V16Lists.both
#check CST2.V16Parse.headZero
#check CST2.V16RankTapes.high
#check CST2.V16RankTapes.marginal
#check CST2.V16RankTapes.bound
#check CST2.V16Switch.fee_le
#check CST2.V16Switch.bound
#check CST2.V16Switch.cover
#check CST2.V16Switch.local_fee
#check CST2.V16Switch.both
#check CST2.V16Switch.coefficient
#check CST2.V16Switch.expansion
#check CST2.V16Switch.claim₁
#check CST2.V16Switch.at₁
#check CST2.V16Switch.transmit
#check CST2.V16Switch.descend
#check CST2.V16Switch.combine_at
#check CST2.V16Switch.split_step
#check CST2.V16Tail.cover
#check CST2.V16Tail.tap
#check CST2.V16Binding.head
#check CST2.V16Binding.terminal
#check CST2.V16Parse.packets
#check CST2.V16Sharing.merge
#check CST2.V16Sharing.criterion
#check CST2.V16Sharing.read
#check CST2.V16Switch.use_key
#check CST2.V16Switch.fired
#check CST2.V16Switch.child_at
#check CST2.V16Switch.grand_at
#check CST2.V16Switch.current
#check CST2.V16Switch.second_weight
#check CST2.V16Switch.following
#check CST2.V16Switch.at₂
#check CST2.V16Switch.at₃
#check CST2.V16Tail.message
#check CST2.V16Tail.scalar
#check CST2.V16Parse.loaded
#check CST2.V16Parse.endpoint_packets
#check CST2.V16Parse.receipt_draws
#check CST2.V16Parse.scalar_setup
#check CST2.V16RankSetup.sharp
#check CST2.V16RankSetup.certified
#check CST2.V16Switch.built
#check CST2.V16Switch.concrete
#check CST2.V16TailWords.low31
#check CST2.V16TailWords.index
#check CST2.V16TailWords.transfer
#check CST2.V16TailWords.scalar
#check CST2.V16ListCost.leftover
#check CST2.V16ListCost.charge
#check CST2.V16ListCost.combined
#check CST2.V16Parse.count
#check CST2.V16Parse.parsed
#check CST2.V16Parse.code_iff
#check CST2.V16Parse.code
#check CST2.V16Parse.aligned
#check CST2.V16TailShape.remaining
#check CST2.V16TailShape.row
#check CST2.V16TailSplit.unit
#check CST2.V16TailSplit.next
#check CST2.V16TailSplit.branches
#check CST2.V16TailSplit.refusal
#check CST2.V16Parse.alignedView
#check CST2.V16Parse.alignedRun
#check CST2.V16RankOutput.sharp
#check CST2.V16RankOutput.certified
#check CST2.V16RankOutput.generated
#check CST2.V16TailCut.finished
#check CST2.V16TailCut.budget
#check CST2.V16TailCut.single
#check CST2.V16TailCut.any_row
#check CST2.V16TailCut.batch
#check CST2.V16Binding.account
#check CST2.V16Binding.charged
#check CST2.V16Binding.clear
#check CST2.V16RankComplete.bounded
#check CST2.V16RankComplete.sharp
#check CST2.V16RankComplete.certified
#check CST2.V16ListWords.charge
#check CST2.V16ListWords.recover
#check CST2.V16RankRead.eval
#check CST2.V16RankRead.done
#check CST2.V16RankRead.fits
#check CST2.V16Theorem.safe
#check CST2.V16Theorem.matched
#check CST2.V16Theorem.transfer
#check CST2.V16ParseZeros.lift_zeros
#check CST2.V16ParseZeros.sample_eq
#check CST2.V16ParseZeros.zeros
#check CST2.V16RankCapped.progression
#check CST2.V16RankCapped.timeout
#check CST2.V16RankCapped.charge
#check CST2.V16RankCapped.certified
#check CST2.V16RankCapped.generated
#check CST2.V16RankCapped.physical
#check CST2.V16Hybrid.retained
#check CST2.V16Hybrid.raw
#check CST2.V16Hybrid.reserve
#check CST2.V16Hybrid.full
#check CST2.V16Hybrid.extra
#check CST2.V16RankListed.lifted
#check CST2.V16RankListed.parsed_lists
#check CST2.V16RankListed.both
#check CST2.V16Loss.additive
#check CST2.V16Concrete.bind_one
#check CST2.V16Concrete.assemble
#check CST2.V16Concrete.from_words
#check CST2.V16Concrete.connected
#check CST2.V16Final.residual
#check CST2.V16Final.paper
#check CST2.V16Final.indexed
#eval IO.println "V16-AXIOMS"
#print axioms CST2.V16CutRate.nonneg
#print axioms CST2.V16CutRate.short
#print axioms CST2.V16CutRate.index
#print axioms CST2.V16CutRate.step
#print axioms CST2.V16CutRate.fee
#print axioms CST2.V16Head.card
#print axioms CST2.V16Head.small
#print axioms CST2.V16Head.subset_prob
#print axioms CST2.V16Head.covers
#print axioms CST2.V16Parse.split_weight
#print axioms CST2.V16Races.hits
#print axioms CST2.V16Races.family
#print axioms CST2.V16Rank.row
#print axioms CST2.V16Rank.lift_dist
#print axioms CST2.V16Rank.injective
#print axioms CST2.V16Rank.combine
#print axioms CST2.V16Read.uniform
#print axioms CST2.V16Read.product_amount
#print axioms CST2.V16Read.single_amount
#print axioms CST2.V16Read.empty_amount
#print axioms CST2.V16Read.paid_product
#print axioms CST2.V16Read.paid_single
#print axioms CST2.V16Read.paid_empty
#print axioms CST2.V16Schedule.max_cases
#print axioms CST2.V16Schedule.beta_mem
#print axioms CST2.V16Schedule.active_key
#print axioms CST2.V16Schedule.accepted
#print axioms CST2.V16Schedule.guessed
#print axioms CST2.V16Schedule.unseen_gate
#print axioms CST2.V16Schedule.unseen_work
#print axioms CST2.V16Schedule.invalid_receipt
#print axioms CST2.V16Schedule.remaining
#print axioms CST2.V16Schedule.transfer
#print axioms CST2.V16Schedule.tariff
#print axioms CST2.V16Schedule.audit_path
#print axioms CST2.V16Switch.gates
#print axioms CST2.V16Switch.cap_rows
#print axioms CST2.V16Switch.paid
#print axioms CST2.V16Switch.original
#print axioms CST2.V16Switch.init
#print axioms CST2.V16TailDigits.injective
#print axioms CST2.V16TailDigits.value
#print axioms CST2.V16Tail.rate_eq
#print axioms CST2.V16Transport.map_fiber
#print axioms CST2.V16Transport.avg_pull
#print axioms CST2.V16Transport.bound
#print axioms CST2.V16Transport.guess
#print axioms CST2.V16Transport.audit_path
#print axioms CST2.V16Transport.audit_hist
#print axioms CST2.V16Menu.unchanged
#print axioms CST2.V16Menu.one
#print axioms CST2.V16Menu.used
#print axioms CST2.V16Menu.record
#print axioms CST2.V16Menu.cover
#print axioms CST2.V16Parse.readBack_pack
#print axioms CST2.V16Parse.octets
#print axioms CST2.V16Parse.lookup
#print axioms CST2.V16RankOctet.inject
#print axioms CST2.V16RankOctet.agree
#print axioms CST2.V16RankOctet.listed
#print axioms CST2.V16Switch.parents
#print axioms CST2.V16Switch.shape
#print axioms CST2.V16Switch.nonzero
#print axioms CST2.V16Switch.prefixes
#print axioms CST2.V16Switch.sync
#print axioms CST2.V16Tail.encode
#print axioms CST2.V16TailTransfer.all_rows
#print axioms CST2.V16TailTransfer.completed_table
#print axioms CST2.V16TailTransfer.atom
#print axioms CST2.V16Zero.coefficient
#print axioms CST2.V16Zero.count
#print axioms CST2.V16Zero.inflate
#print axioms CST2.V16Zero.budget
#print axioms CST2.V16Zero.check
#print axioms CST2.V16Zero.sharp
#print axioms CST2.V16Zero.both
#print axioms CST2.V16Index.positive
#print axioms CST2.V16Index.nonneg
#print axioms CST2.V16Index.reads
#print axioms CST2.V16Index.charge
#print axioms CST2.V16Lists.score
#print axioms CST2.V16Lists.first
#print axioms CST2.V16Lists.second
#print axioms CST2.V16Lists.inputs
#print axioms CST2.V16Lists.simultaneous
#print axioms CST2.V16Lists.domains
#print axioms CST2.V16Lists.both
#print axioms CST2.V16Parse.headZero
#print axioms CST2.V16RankTapes.high
#print axioms CST2.V16RankTapes.marginal
#print axioms CST2.V16RankTapes.bound
#print axioms CST2.V16Switch.fee_le
#print axioms CST2.V16Switch.bound
#print axioms CST2.V16Switch.cover
#print axioms CST2.V16Switch.local_fee
#print axioms CST2.V16Switch.both
#print axioms CST2.V16Switch.coefficient
#print axioms CST2.V16Switch.expansion
#print axioms CST2.V16Switch.claim₁
#print axioms CST2.V16Switch.at₁
#print axioms CST2.V16Switch.transmit
#print axioms CST2.V16Switch.descend
#print axioms CST2.V16Switch.combine_at
#print axioms CST2.V16Switch.split_step
#print axioms CST2.V16Tail.cover
#print axioms CST2.V16Tail.tap
#print axioms CST2.V16Binding.head
#print axioms CST2.V16Binding.terminal
#print axioms CST2.V16Parse.packets
#print axioms CST2.V16Sharing.merge
#print axioms CST2.V16Sharing.criterion
#print axioms CST2.V16Sharing.read
#print axioms CST2.V16Switch.use_key
#print axioms CST2.V16Switch.fired
#print axioms CST2.V16Switch.child_at
#print axioms CST2.V16Switch.grand_at
#print axioms CST2.V16Switch.current
#print axioms CST2.V16Switch.second_weight
#print axioms CST2.V16Switch.following
#print axioms CST2.V16Switch.at₂
#print axioms CST2.V16Switch.at₃
#print axioms CST2.V16Tail.message
#print axioms CST2.V16Tail.scalar
#print axioms CST2.V16Parse.loaded
#print axioms CST2.V16Parse.endpoint_packets
#print axioms CST2.V16Parse.receipt_draws
#print axioms CST2.V16Parse.scalar_setup
#print axioms CST2.V16RankSetup.sharp
#print axioms CST2.V16RankSetup.certified
#print axioms CST2.V16Switch.built
#print axioms CST2.V16Switch.concrete
#print axioms CST2.V16TailWords.low31
#print axioms CST2.V16TailWords.index
#print axioms CST2.V16TailWords.transfer
#print axioms CST2.V16TailWords.scalar
#print axioms CST2.V16ListCost.leftover
#print axioms CST2.V16ListCost.charge
#print axioms CST2.V16ListCost.combined
#print axioms CST2.V16Parse.count
#print axioms CST2.V16Parse.parsed
#print axioms CST2.V16Parse.code_iff
#print axioms CST2.V16Parse.code
#print axioms CST2.V16Parse.aligned
#print axioms CST2.V16TailShape.remaining
#print axioms CST2.V16TailShape.row
#print axioms CST2.V16TailSplit.unit
#print axioms CST2.V16TailSplit.next
#print axioms CST2.V16TailSplit.branches
#print axioms CST2.V16TailSplit.refusal
#print axioms CST2.V16Parse.alignedView
#print axioms CST2.V16Parse.alignedRun
#print axioms CST2.V16RankOutput.sharp
#print axioms CST2.V16RankOutput.certified
#print axioms CST2.V16RankOutput.generated
#print axioms CST2.V16TailCut.finished
#print axioms CST2.V16TailCut.budget
#print axioms CST2.V16TailCut.single
#print axioms CST2.V16TailCut.any_row
#print axioms CST2.V16TailCut.batch
#print axioms CST2.V16Binding.account
#print axioms CST2.V16Binding.charged
#print axioms CST2.V16Binding.clear
#print axioms CST2.V16RankComplete.bounded
#print axioms CST2.V16RankComplete.sharp
#print axioms CST2.V16RankComplete.certified
#print axioms CST2.V16ListWords.charge
#print axioms CST2.V16ListWords.recover
#print axioms CST2.V16RankRead.eval
#print axioms CST2.V16RankRead.done
#print axioms CST2.V16RankRead.fits
#print axioms CST2.V16Theorem.safe
#print axioms CST2.V16Theorem.matched
#print axioms CST2.V16Theorem.transfer
#print axioms CST2.V16ParseZeros.lift_zeros
#print axioms CST2.V16ParseZeros.sample_eq
#print axioms CST2.V16ParseZeros.zeros
#print axioms CST2.V16RankCapped.progression
#print axioms CST2.V16RankCapped.timeout
#print axioms CST2.V16RankCapped.charge
#print axioms CST2.V16RankCapped.certified
#print axioms CST2.V16RankCapped.generated
#print axioms CST2.V16RankCapped.physical
#print axioms CST2.V16Hybrid.retained
#print axioms CST2.V16Hybrid.raw
#print axioms CST2.V16Hybrid.reserve
#print axioms CST2.V16Hybrid.full
#print axioms CST2.V16Hybrid.extra
#print axioms CST2.V16RankListed.lifted
#print axioms CST2.V16RankListed.parsed_lists
#print axioms CST2.V16RankListed.both
#print axioms CST2.V16Loss.additive
#print axioms CST2.V16Concrete.bind_one
#print axioms CST2.V16Concrete.assemble
#print axioms CST2.V16Concrete.from_words
#print axioms CST2.V16Concrete.connected
#print axioms CST2.V16Final.residual
#print axioms CST2.V16Final.paper
#print axioms CST2.V16Final.indexed
