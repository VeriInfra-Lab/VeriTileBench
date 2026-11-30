import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.Geometry
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ProjectedRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceProjection.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceKeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FullRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceMaskRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceHeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceScore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.OutputGather
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.Writeback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp tokens model nan16 witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open FiniteAngleCast (FiniteMemory)
open BufferBounds (bounds)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 18000000
private abbrev part (body : List ComputeStmt) (start len : Nat) := (body.drop start).take len

theorem reference_projection (rest : Algebra Word) (s : State Word)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = FP.PermutePair.store32 keyWidth)
    (data : ProjectedRun.Operands "" s) :
    ∃ t, Trace (backend rest) bounds (part Kernels.original.surfaceBody 186 106) s t ∧
      ProjectedRun.Result "" t := by
  let n := ReferenceProjection.names
  have args : ProjectedRun.Operands "candidate_" (relabel n.symm s) :=
    ⟨source_memory (names := n) (by decide +kernel) data.tokens,
      source_memory (names := n) (by decide +kernel) data.queryWeight,
      source_memory (names := n) (by decide +kernel) data.queryGain,
      source_memory (names := n) (by decide +kernel) data.queryHeads,
      source_memory (names := n) (by decide +kernel) data.keyWeight,
      source_memory (names := n) (by decide +kernel) data.keyGain,
      source_memory (names := n) (by decide +kernel) data.keyHeads,
      source_memory (names := n) (by decide +kernel) data.outputWeight⟩
  obtain ⟨u,ran,words⟩ := ProjectedRun.candidate (primitive rest) _ divisor args
  refine ⟨_,ReferenceProjection.Block.transport _ s u ran, ?_⟩
  exact ⟨target_memory (names := n) (by decide +kernel) words.query,
    target_memory (names := n) (by decide +kernel) words.latent,
    target_memory (names := n) (by decide +kernel) words.normalized,
    target_memory (names := n) (by decide +kernel) words.keyHeads,
    target_memory (names := n) (by decide +kernel) words.outputWeight⟩

private abbrev body := Kernels.original.surfaceBody
private def AllowedMask (s : State Word) : Prop :=
  s.mem "vwhere" 55296 = bf plus16 ∨ s.mem "vwhere" 55296 = bf FP.FA4MLA.mask16
private def Selected (s : State Word) := s.mem "vcat_4" 64 = Cell.mk .int 192

structure Prefix (s : State Word) : Prop where
  data : ProjectedRun.Result "" s
  cosine : FiniteMemory s "vto_copy_14" 18432
  sine : FiniteMemory s "vto_copy_15" 18432
  mask : AllowedMask s
  selection : Selected s

private theorem read_mask {s t : State Word} {M : Algebra Word} {code : List ComputeStmt}
    (run : Trace M bounds code s t) (free : code.all (avoids "vwhere") = Bool.true) (m : AllowedMask s) : AllowedMask t := by
  have word := preserved M "vwhere" 55296 code free s t run.ran
  exact m.elim (fun hit => Or.inl (word.trans hit)) (fun miss => Or.inr (word.trans miss))

private theorem read_selected {s t : State Word} {M : Algebra Word} {code : List ComputeStmt}
    (run : Trace M bounds code s t) (free : code.all (avoids "vcat_4") = Bool.true) (m : Selected s) : Selected t :=
  (preserved M "vcat_4" 64 code free s t run.ran).trans m

theorem prepareInputs (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (tokensAll : MemoryAs s "input0" 147456 (fun i => bf (tokens i)))
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = FP.PermutePair.store32 keyWidth) :
    ∃ t, Trace (backend rest) bounds (body.take 292) s t ∧ Prefix t := by
  obtain ⟨a, params, prepared, tokensReady⟩ := ParameterPreparation.original rest s input tokensAll
  obtain ⟨b, geo, cos, sin⟩ := Geometry.original rest a
  obtain ⟨c, maskRun, _, masks⟩ := ReferenceMaskRun.execute rest b
  obtain ⟨e, select, index⟩ := Geometry.selection (backend rest) c
  have passed := geo.concat (maskRun.concat select)
  have operands : ProjectedRun.Operands "" e :=
    ⟨keep passed (by decide +kernel) tokensReady,
      keep passed (by decide +kernel) prepared.queryWeight,
      keep passed (by decide +kernel) prepared.queryGain,
      keep passed (by decide +kernel) prepared.queryHeads,
      keep passed (by decide +kernel) prepared.keyWeight,
      keep passed (by decide +kernel) prepared.keyGain,
      keep passed (by decide +kernel) prepared.keyHeads,
      keep passed (by decide +kernel) prepared.outputWeight⟩
  obtain ⟨t, project, values⟩ := reference_projection rest e divisor operands
  have later := maskRun.concat (select.concat project)
  exact ⟨t, pin (params.concat (passed.concat project)) (by rfl), ⟨values,
    Geometry.finite_keep later (by decide +kernel) cos, Geometry.finite_keep later (by decide +kernel) sin,
    read_mask (select.concat project) (by decide +kernel) (masks 55296 (by decide)),
    read_selected project (by decide +kernel) index⟩⟩

attribute [local irreducible] Writeback.OutputStore.evaluate OutputGather.evaluate in
theorem execute (rest : Algebra Word) (job : Invocation Word)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = FP.PermutePair.store32 keyWidth) :
    ∃ t, Trace (backend rest) bounds body (job.initial WitnessInput.sample) t ∧ t.mem "out" 32768 = bf nan16 := by
  let m := primitive rest
  obtain ⟨a, prefixRun, ready⟩ := prepareInputs rest _ (WitnessInput.parameters job) (WitnessInput.tokens_all job) divisor
  obtain ⟨b, key, _, heads⟩ := ReferenceKeyHeads.execute m bounds a ready.data.normalized ready.data.keyHeads
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, qrot, qzeros, _⟩ := FullRotationRun.Query.execute rest b (keep key (by decide +kernel) ready.data.query)
    (Geometry.finite_keep key (by decide +kernel) ready.cosine) (Geometry.finite_keep key (by decide +kernel) ready.sine)
  have before := key.concat qrot
  obtain ⟨d, krot, kzeros, frame⟩ := FullRotationRun.Key.execute rest c (keep before (by decide +kernel) ready.data.latent)
    (Geometry.finite_keep before (by decide +kernel) ready.cosine) (Geometry.finite_keep before (by decide +kernel) ready.sine)
  have rotated := before.concat krot
  have q := keep rotated (by decide +kernel) ready.data.query
  have k := keep (qrot.concat krot) (by decide +kernel) heads
  have qz : local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords.ZeroMemory d "vcat_5" 147456 := by
    intro i hi
    obtain ⟨sign,z⟩ := qzeros i hi
    exact ⟨sign, (frame "vcat_5" i (by intro stage; cases stage <;> decide)).trans z⟩
  obtain ⟨e, pack, left, right⟩ := ReferenceHeadConcat.execute m d q k qz kzeros
  obtain ⟨u, dot, score⟩ := ReferenceScore.execute m e bounds left right
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have started := rotated.concat (pack.concat dot)
  obtain ⟨v, softmax, nan⟩ := ReferenceLogits.execute
    (local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withSincos rest)) u score
    (read_mask started (by decide +kernel) ready.mask)
  have ended := pack.concat (dot.concat softmax)
  have attention := rotated.concat ended
  obtain ⟨y, value, word⟩ := ReferenceValue.execute m v (nan 0 (by decide))
    (keep ended (by decide +kernel) k) (keep attention (by decide +kernel) ready.data.outputWeight)
  have untilGather := attention.concat value
  let z := OutputGather.evaluate m 49152 "vcat_4" "vmm_4" "vindex_2" y
  have gather : Trace (backend rest) bounds (part body 427 5) y z.val :=
    pin ⟨z.property, OutputGather.safe m 49152 _ _ _ y bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ OutputGather.source
  have selected := OutputGather.selected m y "vcat_4" "vmm_4" "vindex_2" nan16 (read_selected untilGather (by decide +kernel) ready.selection) word
  let t := Writeback.OutputStore.evaluate m 49152 z.val
  have store : Trace (backend rest) bounds (part body 432 4) z.val t.val :=
    pin ⟨t.property, Writeback.OutputStore.safe m 49152 z.val bounds (by decide +kernel) (by decide) (by decide +kernel)⟩ Writeback.OutputStore.source
  have output := Writeback.OutputStore.selected m z.val nan16 selected
  exact ⟨t.val, pin (prefixRun.concat (untilGather.concat (gather.concat store))) (by rfl), output⟩

#axiomsClean reference_projection
#axiomsClean prepareInputs
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceExecution
