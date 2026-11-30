import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalConcatWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalRotationRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalConcatRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OriginalProjection (Projected)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open OriginalConcatCode
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000

private abbrev source := Kernels.original.surfaceBody
private abbrev backend (rest : Algebra Word) := ProjectionRun.backend (withKeyWidth rest)

structure Observed (s : State Word) : Prop where
  query : MemoryAs s "vcat_4" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  key : MemoryAs s "vcat_5" 192 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))
  projected : Projected s

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word := by
  intro i hi
  exact (preserved M r i code readonly s t ran.ran).trans (data i hi)

private theorem bind {M : Algebra Word} {s t : State Word} {a b : List ComputeStmt}
    (ran : Trace M bounds a s t) (same : a = b) : Trace M bounds b s t := same ▸ ran

attribute [local irreducible] Query.evaluate in
private theorem query_at (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 393216) (complete : 192 ≤ rows) (projected : Projected s)
    (rotary : MemoryAs s "vcat_2" 64 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (Query.code rows).surfaceBody s t ∧
      MemoryAs t "vcat_4" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) := by
  have out : rows ≤ bounds "vcat_4" := fit.trans (by decide +kernel)
  have ran := Query.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) out
  exact ⟨_, ran, OriginalConcatWords.query M rows s complete projected.query rotary⟩

attribute [local irreducible] Key.evaluate in
private theorem key_at (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 393216) (complete : 192 ≤ rows)
    (projected : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (rotary : MemoryAs s "vcat_3" 64 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (Key.code rows).surfaceBody s t ∧
      MemoryAs t "vcat_5" 192 (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) := by
  have out : rows ≤ bounds "vcat_5" := fit.trans (by decide +kernel)
  have ran := Key.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) out
  exact ⟨_, ran, OriginalConcatWords.key M rows s complete projected rotary⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) bounds (source.take 352) s t ∧ Observed t := by
  let M := witnessRest (AngleWords.profile (withKeyWidth rest))
  obtain ⟨p, rotary, data⟩ := OriginalRotationRun.execute rest s input
  obtain ⟨q, query, left⟩ := query_at M p 393216 (Nat.le_refl _) (by decide) data.projected data.query
  have queryRan := bind query Query.source
  obtain ⟨t, key, right⟩ := key_at M q 393216 (Nat.le_refl _) (by decide)
    (keep queryRan (by decide +kernel) data.projected.keyValue)
    (keep queryRan (by decide +kernel) data.key)
  have keyRan := bind key Key.source
  have tail := queryRan.concat keyRan
  have contiguous :
      ((source.drop 342).take 5) ++ ((source.drop 347).take 5) = (source.drop 342).take 10 := by
    simpa only [List.drop_drop] using (List.take_add (l := source.drop 342) (i := 5) (j := 5)).symm
  have exactSource : source.take 342 ++ (source.drop 342).take 10 = source.take 352 :=
    (List.take_add (l := source) (i := 342) (j := 10)).symm
  refine ⟨t, bind (rotary.concat (bind tail contiguous)) exactSource,
    ⟨keep keyRan (by decide +kernel) left, right, ?_⟩⟩
  exact ⟨keep tail (by decide +kernel) data.projected.mask,
    keep tail (by decide +kernel) data.projected.query,
    keep tail (by decide +kernel) data.projected.latent,
    keep tail (by decide +kernel) data.projected.keyValue,
    keep tail (by decide +kernel) data.projected.outputWeight⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalConcatRun
