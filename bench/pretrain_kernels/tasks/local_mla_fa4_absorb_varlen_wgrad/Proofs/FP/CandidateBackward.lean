import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BackwardWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateJoinSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateJoinSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateBackwardFirstSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateBackwardFirstSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateBackwardMiddleSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateBackwardMiddleSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateBackwardLastSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateBackwardLastSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientJoin

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx
open CandidateScoreWiden (Segment width)
open CandidateScorePack (ScoreWords)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 19500000

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev chunk (offset size : Nat) := (body.drop offset).take size

private def keyRegion : Segment → RegionName
  | .first => "candidate_vto_copy_53"
  | .middle => "candidate_vto_copy_61"
  | .last => "candidate_vto_copy_69"

private def valueRegion : Segment → RegionName
  | .first => "candidate_vto_copy_54"
  | .middle => "candidate_vto_copy_62"
  | .last => "candidate_vto_copy_70"

private structure Gradients (seg : Segment) (s : State Word) : Prop where
  key : MemoryAs s (keyRegion seg) (8 * (width seg * 192)) (fun _ => bf plus16)
  value : MemoryAs s (valueRegion seg) (8 * (width seg * 128)) (fun _ => bf plus16)

private theorem firstLayout :
    chunk 557 86 ++ chunk 643 23 = chunk 557 109 := rfl

attribute [local irreducible] Kernels.candidate relabel in
private theorem firstRun (rest : Algebra Word) (s : State Word) (data : CandidateBackwardReplay.Inputs s) :
    ∃ t, Trace (backend rest) limits (chunk 557 109) s t ∧ Gradients .first t := by
  let n := CandidateBackwardFirstSource.names
  let M := backend rest
  obtain ⟨a, b, before, after, key, value⟩ :=
    BackwardWords.execute rest .first (relabel n.symm s)
      (CandidateForward.move_inputs (p := n.symm) rfl rfl rfl rfl rfl rfl data)
  have prefixRun := CandidateBackwardFirstSource.Part1.execute M s a before
  have dotRun := CandidateBackwardFirstSource.Part2.execute M (relabel n a) b ((relabel_inverse n.symm a).symm ▸ after)
  exact ⟨relabel n b, pin (prefixRun.concat dotRun) firstLayout,
    ⟨target_memory (names := n) rfl key, target_memory (names := n) rfl value⟩⟩

private theorem middleLayout :
    chunk 666 86 ++ chunk 752 23 = chunk 666 109 := rfl

attribute [local irreducible] Kernels.candidate relabel in
private theorem middleRun (rest : Algebra Word) (s : State Word) (data : CandidateBackwardReplay.Inputs s) :
    ∃ t, Trace (backend rest) limits (chunk 666 109) s t ∧ Gradients .middle t := by
  let n := CandidateBackwardMiddleSource.names
  let M := backend rest
  obtain ⟨a, b, before, after, key, value⟩ :=
    BackwardWords.execute rest .middle (relabel n.symm s)
      (CandidateForward.move_inputs (p := n.symm) rfl rfl rfl rfl rfl rfl data)
  have prefixRun := CandidateBackwardMiddleSource.Part1.execute M s a before
  have dotRun := CandidateBackwardMiddleSource.Part2.execute M (relabel n a) b ((relabel_inverse n.symm a).symm ▸ after)
  exact ⟨relabel n b, pin (prefixRun.concat dotRun) middleLayout,
    ⟨target_memory (names := n) rfl key, target_memory (names := n) rfl value⟩⟩

private theorem lastLayout :
    chunk 775 86 ++ chunk 861 23 = chunk 775 109 := rfl

attribute [local irreducible] Kernels.candidate relabel in
private theorem lastRun (rest : Algebra Word) (s : State Word) (data : CandidateBackwardReplay.Inputs s) :
    ∃ t, Trace (backend rest) limits (chunk 775 109) s t ∧ Gradients .last t := by
  let n := CandidateBackwardLastSource.names
  let M := backend rest
  obtain ⟨a, b, before, after, key, value⟩ :=
    BackwardWords.execute rest .last (relabel n.symm s)
      (CandidateForward.move_inputs (p := n.symm) rfl rfl rfl rfl rfl rfl data)
  have prefixRun := CandidateBackwardLastSource.Part1.execute M s a before
  have dotRun := CandidateBackwardLastSource.Part2.execute M (relabel n a) b ((relabel_inverse n.symm a).symm ▸ after)
  exact ⟨relabel n b, pin (prefixRun.concat dotRun) lastLayout,
    ⟨target_memory (names := n) rfl key, target_memory (names := n) rfl value⟩⟩

private theorem keep_packed {M : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    {r : RegionName} {query : Bool} (ran : Trace M limits c s t)
    (frame : c.all (avoids r) = Bool.true) (words : ScoreWords s r query) : ScoreWords t r query := by
  intro i live
  obtain ⟨w, cell, lane⟩ := words i live
  exact ⟨w, (preserved M r i c frame s t ran.ran).trans cell, lane⟩

private theorem keep_inputs {M : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    (trace : Trace M limits c s t) (data : CandidateBackwardReplay.Inputs s)
    (q : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vcat_7") = Bool.true)
    (k : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vcat_8") = Bool.true)
    (v : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vbmm_6") = Bool.true)
    (u : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vmm_10") = Bool.true)
    (o : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vcat_9") = Bool.true)
    (l : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vcat_10") = Bool.true) :
    CandidateBackwardReplay.Inputs t :=
  ⟨⟨keep_packed trace q data.query, keep_packed trace k data.key, keep trace v data.value,
      keep trace u data.upstream⟩, keep trace o data.outputWord, keep trace l data.lse⟩

private theorem layout :
    chunk 557 109 ++ (chunk 666 109 ++ (chunk 775 109 ++ (chunk 884 5 ++ chunk 889 5))) =
      chunk 557 337 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (data : CandidateBackwardReplay.Inputs s)
    (normalized : CandidateForward.Coefficients s) :
    ∃ t, Trace (backend rest) limits (chunk 557 337) s t ∧
      CandidateGradientJoin.Key.Joined t ∧ CandidateGradientJoin.Value.Joined t ∧
      CandidateForward.Coefficients t := by
  let M := backend rest
  let n := CandidateJoinSource.names
  obtain ⟨a, first, x⟩ := firstRun rest s data
  have aInput := keep_inputs first data (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, middle, y⟩ := middleRun rest a aInput
  have bInput := keep_inputs middle aInput (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, last, z⟩ := lastRun rest b bInput
  have afterFirst := middle.concat last
  have xKey := keep afterFirst (by decide +kernel) x.key
  have yKey := keep last (by decide +kernel) y.key
  have xValue := keep afterFirst (by decide +kernel) x.value
  have yValue := keep last (by decide +kernel) y.value
  obtain ⟨d, keys, key⟩ := CandidateGradientJoin.Key.execute rest (relabel n.symm c)
    (source_memory (names := n) rfl xKey)
    (source_memory (names := n) rfl yKey)
    (source_memory (names := n) rfl z.key)
  let d' := relabel n d
  have keyRun := CandidateJoinSource.Part1.execute M c d keys
  obtain ⟨e, values, value⟩ := CandidateGradientJoin.Value.execute rest (relabel n.symm d')
    (source_memory (names := n) rfl (keep keyRun (by decide +kernel) xValue))
    (source_memory (names := n) rfl (keep keyRun (by decide +kernel) yValue))
    (source_memory (names := n) rfl (keep keyRun (by decide +kernel) z.value))
  have valueRun := CandidateJoinSource.Part2.execute M d' e values
  have ran := first.concat (middle.concat (last.concat (keyRun.concat valueRun)))
  exact ⟨relabel n e, pin ran layout,
    keep valueRun (by decide +kernel) (target_memory (names := n) rfl key),
    target_memory (names := n) rfl value, keep ran (by decide +kernel) normalized⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackward
