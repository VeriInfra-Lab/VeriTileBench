import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedForwardTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedBackwardWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedGradientJoin.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedGradientJoin.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedBackwardFirstSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedBackwardFirstSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedBackwardMiddleSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedBackwardMiddleSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedBackwardLastSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedBackwardLastSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForward

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.BackwardNumbers

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_reuse_varlen_dx
open local_mla_fa4_absorb_varlen_wgrad.CandidateForward (Coefficients)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width)
open local_mla_fa4_absorb_varlen_dx.CandidateScorePack (ScoreWords)
open local_mla_fa4_absorb_reuse_varlen_wgrad
open local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedForwardTrace (dx names)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 22500000

private abbrev limits := local_mla_fa4_absorb_reuse_varlen_wgrad.BufferBounds.bounds
private abbrev body := local_mla_fa4_absorb_reuse_varlen_wgrad.Kernels.candidate.surfaceBody
private abbrev chunk (offset size : Nat) := (body.drop offset).take size

private abbrev view (p : Renaming) (s : State Word) := relabel dx.symm (relabel p.symm s)

private structure Live (p : Renaming) (s : State Word) : Prop where
  ready : ReusedBackwardWords.Inputs (relabel p.symm s)
  logs : JoinedNormalizers.Joined (relabel p.symm s)
  outputs : ForwardOutputCasts.InputZero (relabel p.symm s)

private theorem move_live {s : State Word} {a b : Renaming}
    (q : b.regions (dx.regions "candidate_vcat_7") = a.regions (dx.regions "candidate_vcat_7"))
    (k : b.regions (dx.regions "candidate_vcat_8") = a.regions (dx.regions "candidate_vcat_8"))
    (v : b.regions (dx.regions "candidate_vbmm_6") = a.regions (dx.regions "candidate_vbmm_6"))
    (u : b.regions (dx.regions "candidate_vmm_10") = a.regions (dx.regions "candidate_vmm_10"))
    (l : b.regions (dx.regions "candidate_vcat_10") = a.regions (dx.regions "candidate_vcat_10"))
    (o : b.regions "candidate_vbmm_4" = a.regions "candidate_vbmm_4")
    (d : Live a s) : Live b s := by
  have read {r : RegionName} (same : b.regions (dx.regions r) = a.regions (dx.regions r)) (i : Nat) :
      (view b s).mem r i = (view a s).mem r i :=
    congrArg (fun name => s.mem name i) same
  have score {r : RegionName} {query : Bool}
      (same : b.regions (dx.regions r) = a.regions (dx.regions r))
      (data : ScoreWords (view a s) r query) : ScoreWords (view b s) r query := by
    intro i live
    obtain ⟨w, cell, lane⟩ := data i live
    exact ⟨w, (read same i).trans cell, lane⟩
  have out (i : Nat) : (relabel b.symm s).mem "candidate_vbmm_4" i =
      (relabel a.symm s).mem "candidate_vbmm_4" i := congrArg (fun name => s.mem name i) o
  exact ⟨⟨score q d.ready.query, score k d.ready.key,
    fun i hi => (read v i).trans (d.ready.value i hi), fun i hi => (read u i).trans (d.ready.upstream i hi)⟩,
    fun i hi => (read l i).trans (d.logs i hi),
    fun i hi => (out i).trans (d.outputs i hi)⟩

private theorem preserve_live {M : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    (ran : Trace M limits c s t) (data : Live names s)
    (q : c.all (avoids (names.regions (dx.regions "candidate_vcat_7"))) = Bool.true)
    (k : c.all (avoids (names.regions (dx.regions "candidate_vcat_8"))) = Bool.true)
    (v : c.all (avoids (names.regions (dx.regions "candidate_vbmm_6"))) = Bool.true)
    (u : c.all (avoids (names.regions (dx.regions "candidate_vmm_10"))) = Bool.true)
    (l : c.all (avoids (names.regions (dx.regions "candidate_vcat_10"))) = Bool.true)
    (o : c.all (avoids (names.regions "candidate_vbmm_4")) = Bool.true) : Live names t := by
  have read {r : RegionName} (frame : c.all (avoids (names.regions (dx.regions r))) = Bool.true)
      (i : Nat) : (view names t).mem r i = (view names s).mem r i :=
    preserved M _ i c frame s t ran.ran
  have score {r : RegionName} {query : Bool}
      (frame : c.all (avoids (names.regions (dx.regions r))) = Bool.true)
      (words : ScoreWords (view names s) r query) : ScoreWords (view names t) r query := by
    intro i live
    obtain ⟨w, cell, lane⟩ := words i live
    exact ⟨w, (read frame i).trans cell, lane⟩
  exact ⟨⟨score q data.ready.query, score k data.ready.key,
    fun i hi => (read v i).trans (data.ready.value i hi), fun i hi => (read u i).trans (data.ready.upstream i hi)⟩,
    fun i hi => (read l i).trans (data.logs i hi),
    fun i hi => (preserved M _ i c o s t ran.ran).trans (data.outputs i hi)⟩

private def keyRegion : Segment → RegionName
  | .first => "candidate_vto_copy_44"
  | .middle => "candidate_vto_copy_52"
  | .last => "candidate_vto_copy_60"

private def valueRegion : Segment → RegionName
  | .first => "candidate_vto_copy_45"
  | .middle => "candidate_vto_copy_53"
  | .last => "candidate_vto_copy_61"

private structure Gradients (seg : Segment) (s : State Word) : Prop where
  key : MemoryAs s (keyRegion seg) (8 * (width seg * 192)) (fun _ => bf plus16)
  value : MemoryAs s (valueRegion seg) (8 * (width seg * 128)) (fun _ => bf plus16)

private theorem written {p : Renaming} {s : State Word} {r dst : RegionName} {n : Nat} {v : Nat → Cell Word}
    (mapped : p.regions (dx.regions r) = dst)
    (data : MemoryAs (relabel dx.symm s) r n v) : MemoryAs (relabel p s) dst n v :=
  target_memory (names := p) mapped (relabel_inverse dx s ▸ target_memory (names := dx) rfl data)

private theorem firstLayout :
    chunk 646 86 ++ chunk 732 23 = chunk 646 109 := rfl

attribute [local irreducible] local_mla_fa4_absorb_reuse_varlen_wgrad.Kernels.candidate relabel in
private theorem firstRun (rest : Algebra Word) (s : State Word) (data : Live names s) :
    ∃ t, Trace (backend rest) limits (chunk 646 109) s t ∧ Gradients .first t := by
  let n := ReusedBackwardFirstSource.names
  let M := backend rest
  have view : Live n s := move_live (a := names) (b := n) rfl rfl rfl rfl rfl rfl data
  obtain ⟨a, b, before, after, key, value⟩ :=
    ReusedBackwardWords.execute rest .first (relabel n.symm s) view.ready view.logs view.outputs
  have first := ReusedBackwardFirstSource.Part1.execute M s a before
  have later := ReusedBackwardFirstSource.Part2.execute M (relabel n a) b ((relabel_inverse n.symm a).symm ▸ after)
  exact ⟨relabel n b, pin (first.concat later) firstLayout,
    ⟨written (p := n) rfl key, written (p := n) rfl value⟩⟩

private theorem middleLayout :
    chunk 755 86 ++ chunk 841 23 = chunk 755 109 := rfl

attribute [local irreducible] local_mla_fa4_absorb_reuse_varlen_wgrad.Kernels.candidate relabel in
private theorem middleRun (rest : Algebra Word) (s : State Word) (data : Live names s) :
    ∃ t, Trace (backend rest) limits (chunk 755 109) s t ∧ Gradients .middle t := by
  let n := ReusedBackwardMiddleSource.names
  let M := backend rest
  have view : Live n s := move_live (a := names) (b := n) rfl rfl rfl rfl rfl rfl data
  obtain ⟨a, b, before, after, key, value⟩ :=
    ReusedBackwardWords.execute rest .middle (relabel n.symm s) view.ready view.logs view.outputs
  have first := ReusedBackwardMiddleSource.Part1.execute M s a before
  have later := ReusedBackwardMiddleSource.Part2.execute M (relabel n a) b ((relabel_inverse n.symm a).symm ▸ after)
  exact ⟨relabel n b, pin (first.concat later) middleLayout,
    ⟨written (p := n) rfl key, written (p := n) rfl value⟩⟩

private theorem lastLayout :
    chunk 864 86 ++ chunk 950 23 = chunk 864 109 := rfl

attribute [local irreducible] local_mla_fa4_absorb_reuse_varlen_wgrad.Kernels.candidate relabel in
private theorem lastRun (rest : Algebra Word) (s : State Word) (data : Live names s) :
    ∃ t, Trace (backend rest) limits (chunk 864 109) s t ∧ Gradients .last t := by
  let n := ReusedBackwardLastSource.names
  let M := backend rest
  have view : Live n s := move_live (a := names) (b := n) rfl rfl rfl rfl rfl rfl data
  obtain ⟨a, b, before, after, key, value⟩ :=
    ReusedBackwardWords.execute rest .last (relabel n.symm s) view.ready view.logs view.outputs
  have first := ReusedBackwardLastSource.Part1.execute M s a before
  have later := ReusedBackwardLastSource.Part2.execute M (relabel n a) b ((relabel_inverse n.symm a).symm ▸ after)
  exact ⟨relabel n b, pin (first.concat later) lastLayout,
    ⟨written (p := n) rfl key, written (p := n) rfl value⟩⟩

private theorem layout :
    chunk 646 109 ++ (chunk 755 109 ++ (chunk 864 109 ++ (chunk 973 5 ++ chunk 978 5))) =
      chunk 646 337 := rfl

attribute [local irreducible] local_mla_fa4_absorb_reuse_varlen_wgrad.Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (ready : ReusedBackwardWords.Inputs (relabel names.symm s))
    (logs : JoinedNormalizers.Joined (relabel names.symm s))
    (outputs : ForwardOutputCasts.InputZero (relabel names.symm s))
    (normalized : Coefficients s) :
    ∃ t, Trace (backend rest) limits (chunk 646 337) s t ∧
      MemoryAs t "candidate_vcat_11" 196608 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_12" 131072 (fun _ => bf plus16) ∧ Coefficients t := by
  let M := backend rest
  let n := ReusedGradientJoin.names
  have data : Live names s :=
    ⟨ready, logs, outputs⟩
  obtain ⟨a, first, x⟩ := firstRun rest s data
  have aInput := preserve_live first data (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, middle, y⟩ := middleRun rest a aInput
  have bInput := preserve_live middle aInput (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  have keyRun := ReusedGradientJoin.Part1.execute M c d keys
  obtain ⟨e, values, value⟩ := CandidateGradientJoin.Value.execute rest (relabel n.symm d')
    (source_memory (names := n) rfl (keep keyRun (by decide +kernel) xValue))
    (source_memory (names := n) rfl (keep keyRun (by decide +kernel) yValue))
    (source_memory (names := n) rfl (keep keyRun (by decide +kernel) z.value))
  have valueRun := ReusedGradientJoin.Part2.execute M d' e values
  have ran := first.concat (middle.concat (last.concat (keyRun.concat valueRun)))
  exact ⟨relabel n e, pin ran layout,
    keep valueRun (by decide +kernel) (target_memory (names := n) rfl key),
    target_memory (names := n) rfl value, keep ran (by decide +kernel) normalized⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.BackwardNumbers
