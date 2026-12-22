import RangeParity

-- Inspect both the result and its input fields. Axiom lists alone omit hypotheses.
#check RangeParity.Online.arbitrary_tapes
#print RangeParity.Online.Params.LegalStream
#print RangeParity.Online.Params.hit
#print RangeParity.Online.Params.Q
#print RangeParity.Online.Params.U
#print RangeParity.Online.Params.MQ.total
#print RangeParity.Online.Params.MQ.accuracy
#print axioms RangeParity.Online.arbitrary_tapes
#print axioms RangeParity.integrate_bound
#print axioms RangeParity.Online.Params.query_tape
#print axioms RangeParity.Online.Params.MQ.tape_bound
#print axioms RangeParity.Online.Params.legalStream
#print axioms RangeParity.Online.Params.request_input
#print axioms RangeParity.Execution.Stream.prefix_eq
#check RangeParity.Online.final_query
#check RangeParity.Online.interleaved
#check RangeParity.Online.Params.legal
#check RangeParity.Online.Params.windows
#print RangeParity.Execution.Machine
#print RangeParity.Online.Params
#print RangeParity.Online.Params.truth
#print RangeParity.Online.Params.MQ.expected
#print RangeParity.Law

#print axioms RangeParity.Online.final_query
#print axioms RangeParity.Online.final_query_avg
#print axioms RangeParity.Online.interleaved
#print axioms RangeParity.Online.Params.legal
#print axioms RangeParity.Online.Params.grid
#print axioms RangeParity.Online.Params.windows
#print axioms RangeParity.Online.Params.certificates
#print axioms RangeParity.Online.Params.tradeoff
#print axioms RangeParity.Online.Params.MQ.randomized
#print axioms RangeParity.Online.Params.MQ.of_pointwise
#print axioms RangeParity.Online.large_horizon
#print axioms RangeParity.Law.randomized_lower

#check RangeParity.TrialsModel.five_thirds
#check RangeParity.TrialsModel.certificates
#print RangeParity.TrialsModel
#print RangeParity.TrialsModel.Window
#print RangeParity.Cycle
#print RangeParity.Cycle.Patch
#print RangeParity.BadCharge.Work
#print RangeParity.Run.HasCertificates

#print axioms RangeParity.TrialsModel.five_thirds
#print axioms RangeParity.TrialsModel.certificates
#print axioms RangeParity.Run.certificates_of_epochs
#print axioms RangeParity.Broadcast.expansion
#print axioms RangeParity.Broadcast.represented
#print axioms RangeParity.ReplayProgram.compressCapped_spec
#print axioms RangeParity.FirstMask.ReplayData.BaseCode.recover
#print axioms RangeParity.FirstMask.ReplayData.ts_spec
#print axioms RangeParity.FirstMask.ReplayData.TrialMap.retained_mass
#print axioms RangeParity.CompiledMask.FilterData.accurate
#print axioms RangeParity.Compile.Program.expand
#print axioms RangeParity.RankCompression.compressed_dominance
#print axioms RangeParity.ExposureDigits.fibers
#print axioms RangeParity.Run.five_thirds_of_certificates
#print axioms RangeParity.Run.five_thirds_scale
#print axioms RangeParity.Run.cheap_epoch
#print axioms RangeParity.FirstMask.Coupling.preserve
#print axioms RangeParity.SecondMask.Expansion.error
#print axioms RangeParity.CoeffNorm.expansion
#print axioms RangeParity.Damping.exists_filter
#print axioms RangeParity.Exposure.small
#print axioms RangeParity.Repeats.uniform_exceptional_bound
#print axioms RangeParity.Load.conditional
#print axioms RangeParity.Geometry.interleaved_reduction
#print axioms RangeParity.batch_filter
#print axioms RangeParity.Prequery.Protocol.views_bound
#print axioms RangeParity.Exposure.interactive_small
