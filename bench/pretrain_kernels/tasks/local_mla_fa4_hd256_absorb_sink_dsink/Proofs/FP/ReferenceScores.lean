import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.OriginalScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane oldCausalWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd
open HeadConcatenationExecution
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
attribute [local irreducible] Transfers

private abbrev former := ProjectionPrefix.bounds
private abbrev limits := WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev block (i n : Nat) := (donor.drop i).take n
private abbrev Model := SinkPreparation.model

abbrev HeadQuery (s : State Word) :=
  MemoryAs s "vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))
abbrev HeadKey (s : State Word) :=
  MemoryAs s "vmm_3" 917504 (fun i => bf (headLane Bool.false (decide (i % 448 = 0))))
abbrev RopeQuery (s : State Word) := MemoryAs s "vcat" 131072 (fun _ => bf plus16)
abbrev RopeKey (s : State Word) := MemoryAs s "vcat_1" 16384 (fun _ => bf plus16)
abbrev Mask (s : State Word) := MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))
abbrev Scores (s : State Word) := MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16)

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M former code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem score_layout :
    block 293 4 ++ (block 297 5 ++ block 302 5) = block 293 14 := rfl

attribute [local irreducible] runOriginal55 runOriginal56 in
private theorem scores (rest : Algebra Word) (s : State Word) (mask : Mask s)
    (q : MemoryAs s "vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (k : MemoryAs s "vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (Model rest) former (block 293 14) s t ∧ Scores t := by
  let cfg := witnessRest (SinkPreparation.literalRest rest)
  let primitive := projectionRest cfg
  obtain ⟨a, dot, _, score⟩ := runScoreOriginal54 cfg former s q k
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let b := runOriginal55 cfg 262144 a
  have scaled : Trace (Model rest) former (block 297 5) a b.val :=
    pin ⟨b.property, safeOriginal55 cfg 262144 a former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ widthOriginal55_exact
  have scaledWords := stageWordsOriginal55 cfg 262144 a (by decide) score
  let t := runOriginal56 primitive 262144 b.val
  have added : Trace (Model rest) former (block 302 5) b.val t.val :=
    pin ⟨t.property, safeOriginal56 primitive 262144 b.val former
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩ widthOriginal56_exact
  have reads := keep (dot.concat scaled) (by decide +kernel) mask
  exact ⟨t.val, pin (dot.concat (scaled.concat added)) score_layout,
    stageWordsOriginal56 primitive 262144 b.val (by decide) scaledWords reads⟩


private theorem layout :
    block 283 5 ++ (block 288 5 ++ block 293 14) = block 283 24 := rfl

private theorem binding : block 283 24 = (target.drop 283).take 24 := rfl

private def ports : List RegionName :=
  ["vmm_1", "vmm_3", "vcat", "vcat_1", "vcat_2", "vcat_3", "vbmm", "vmul_20", "vmasked_fill", "vadd_6"]

private theorem capacity (r : RegionName) (present : r ∈ ports) : former r = limits r := by
  have matching : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r present)

private theorem transport_limits (M : Algebra Word) :
    Transfers M former limits (block 283 24) := by prove_bound_transfer capacity

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (query : HeadQuery s) (key : HeadKey s)
    (queryRope : RopeQuery s) (keyRope : RopeKey s) (mask : Mask s) :
    ∃ t, Trace (Model rest) limits ((target.drop 283).take 24) s t ∧ Scores t := by
  obtain ⟨a, ranA, q, _⟩ := OriginalQuery.execute rest s query queryRope
  obtain ⟨b, ranB, k, _⟩ := OriginalKey.execute rest a
    (keep ranA (by decide +kernel) key) (keep ranA (by decide +kernel) keyRope)
  obtain ⟨t, ranC, words⟩ := scores rest b (keep (ranA.concat ranB) (by decide +kernel) mask)
    (keep ranB (by decide +kernel) q) k
  have donorRun := pin (ranA.concat (ranB.concat ranC)) layout
  have verified : Trace (Model rest) limits (block 283 24) s t :=
    ⟨donorRun.ran, trace _ _ _ _ (transport_limits _) s donorRun.safe⟩
  exact ⟨t, pin verified binding, words⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceScores
