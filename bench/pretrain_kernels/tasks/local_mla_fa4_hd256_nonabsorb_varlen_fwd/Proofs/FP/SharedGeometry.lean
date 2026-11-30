import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.SharedGeometry

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
attribute [local irreducible] Transfers

private abbrev former := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.BufferBounds.bounds
private abbrev limits := ProjectionPrefix.bounds
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private theorem adjacent (body : List ComputeStmt) (start first second : Nat) :
    slice body start first ++ slice body (start+first) second = slice body start (first+second) := by
  simp only [slice, List.take_add, List.drop_drop]

namespace Original

private abbrev sourceBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.Kernels.original.surfaceBody
private abbrev targetBody := Kernels.original.surfaceBody

private def ports : List RegionName :=
  ["input0", "vbitwise_and", "vcat", "vcat_1", "vcat_2", "vcos", "vcumsum_1", "vdiv", "veq", "vindex", "vindex_1", "vmm", "vmul_7", "vmul_8", "vne", "vpow_1", "vpow_2", "vreciprocal", "vsin", "vsub", "vsub_1", "vto_copy", "vto_copy_14", "vto_copy_15", "vto_copy_18", "vtril", "vwhere"]

private theorem capacities : ports.all (fun r => decide (former r = limits r)) = Bool.true := by
  decide +kernel

private theorem capacity (r : RegionName) (live : r ∈ ports) : former r = limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r live)

private theorem block80 : slice sourceBody 80 4 = slice targetBody 80 4 := rfl

private theorem block80Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 80 4) := by
  prove_bound_transfer capacity

private theorem block84 : slice sourceBody 84 25 = slice targetBody 84 25 := rfl

private theorem block84Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 84 25) := by
  prove_bound_transfer capacity

private theorem block109 : slice sourceBody 109 35 = slice targetBody 109 35 := rfl

private theorem block109Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 109 35) := by
  prove_bound_transfer capacity

private theorem block144 : slice sourceBody 144 20 = slice targetBody 144 20 := rfl

private theorem block144Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 144 20) := by
  prove_bound_transfer capacity

private theorem block164 : slice sourceBody 164 20 = slice targetBody 164 20 := rfl

private theorem block164Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 164 20) := by
  prove_bound_transfer capacity

private theorem block184 : slice sourceBody 184 16 = slice targetBody 184 16 := rfl

private theorem block184Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 184 16) := by
  prove_bound_transfer capacity

private theorem sourceBodyLayout :
    slice sourceBody 80 4 ++ (slice sourceBody 84 25 ++ (slice sourceBody 109 35 ++ (slice sourceBody 144 20 ++ (slice sourceBody 164 20 ++ (slice sourceBody 184 16))))) = slice sourceBody 80 120 := by
  rw [adjacent sourceBody 164 20 16, adjacent sourceBody 144 20 36, adjacent sourceBody 109 35 56, adjacent sourceBody 84 25 91, adjacent sourceBody 80 4 116]

private theorem targetBodyLayout :
    slice targetBody 80 4 ++ (slice targetBody 84 25 ++ (slice targetBody 109 35 ++ (slice targetBody 144 20 ++ (slice targetBody 164 20 ++ (slice targetBody 184 16))))) = slice targetBody 80 120 := by
  rw [adjacent targetBody 164 20 16, adjacent targetBody 144 20 36, adjacent targetBody 109 35 56, adjacent targetBody 84 25 91, adjacent targetBody 80 4 116]

private theorem same : slice sourceBody 80 120 = slice targetBody 80 120 := by
  rw [← sourceBodyLayout, ← targetBodyLayout, block80, block84, block109, block144, block164, block184]

private theorem safe (M : Algebra Word) : Transfers M former limits (slice sourceBody 80 120) := by
  rw [← sourceBodyLayout]
  exact append (block80Safe M) (append (block84Safe M) (append (block109Safe M) (append (block144Safe M) (append (block164Safe M) ((block184Safe M))))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice sourceBody 80 120) s t) :
    Trace M limits (slice targetBody 80 120) s t :=
  pin ⟨ran.ran, trace M former limits _ (safe M) _ ran.safe⟩ same

#axiomsClean execute
theorem geometry (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice sourceBody 80 64) s t) :
    Trace M limits (slice targetBody 80 64) s t := by
  have left : slice sourceBody 80 4 ++ (slice sourceBody 84 25 ++ slice sourceBody 109 35) =
      slice sourceBody 80 64 := by
    rw [adjacent sourceBody 84 25 35, adjacent sourceBody 80 4 60]
  have right : slice targetBody 80 4 ++ (slice targetBody 84 25 ++ slice targetBody 109 35) =
      slice targetBody 80 64 := by
    rw [adjacent targetBody 84 25 35, adjacent targetBody 80 4 60]
  have same : slice sourceBody 80 64 = slice targetBody 80 64 := by
    rw [← left, ← right, block80, block84, block109]
  have safe : Transfers M former limits (slice sourceBody 80 64) := by
    rw [← left]
    exact append (block80Safe M) (append (block84Safe M) (block109Safe M))
  exact pin ⟨ran.ran, trace M former limits _ safe _ ran.safe⟩ same

#axiomsClean geometry
private theorem maskTailSource : slice sourceBody 164 18 = slice targetBody 164 18 := rfl

private theorem maskTailSafe (M : Algebra Word) : Transfers M former limits (slice sourceBody 164 18) := by
  prove_bound_transfer capacity

theorem maskTransfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice sourceBody 144 38) s t) :
    Trace M limits (slice targetBody 144 38) s t := by
  have left : slice sourceBody 144 20 ++ slice sourceBody 164 18 = slice sourceBody 144 38 :=
    adjacent sourceBody 144 20 18
  have right : slice targetBody 144 20 ++ slice targetBody 164 18 = slice targetBody 144 38 :=
    adjacent targetBody 144 20 18
  have same : slice sourceBody 144 38 = slice targetBody 144 38 := by
    rw [← left, ← right, block144, maskTailSource]
  have caps : Transfers M former limits (slice sourceBody 144 38) := by
    rw [← left]
    exact append (block144Safe M) (maskTailSafe M)
  exact pin ⟨ran.ran, trace M former limits _ caps _ ran.safe⟩ same

#axiomsClean maskTransfer

end Original

namespace Candidate

private abbrev sourceBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody
private abbrev targetBody := Kernels.candidate.surfaceBody

private def ports : List RegionName :=
  ["candidate_vadd_2", "candidate_vcat", "candidate_vcat_1", "candidate_vcos", "candidate_vdiv", "candidate_vindex", "candidate_vindex_1", "candidate_vmean", "candidate_vmm", "candidate_vmul_10", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1", "candidate_vpow_2", "candidate_vreciprocal", "candidate_vrsqrt", "candidate_vsin", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_14", "candidate_vto_copy_15", "candidate_vto_copy_18", "candidate_vto_copy_19", "input0"]

private theorem capacities : ports.all (fun r => decide (former r = limits r)) = Bool.true := by
  decide +kernel

private theorem capacity (r : RegionName) (live : r ∈ ports) : former r = limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r live)

private theorem block80 : slice sourceBody 80 4 = slice targetBody 80 4 := rfl

private theorem block80Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 80 4) := by
  prove_bound_transfer capacity

private theorem block84 : slice sourceBody 84 25 = slice targetBody 84 25 := rfl

private theorem block84Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 84 25) := by
  prove_bound_transfer capacity

private theorem block109 : slice sourceBody 109 35 = slice targetBody 109 35 := rfl

private theorem block109Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 109 35) := by
  prove_bound_transfer capacity

private theorem block144 : slice sourceBody 144 20 = slice targetBody 144 20 := rfl

private theorem block144Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 144 20) := by
  prove_bound_transfer capacity

private theorem block164 : slice sourceBody 164 20 = slice targetBody 164 20 := rfl

private theorem block164Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 164 20) := by
  prove_bound_transfer capacity

private theorem block184 : slice sourceBody 184 10 = slice targetBody 184 10 := rfl

private theorem block184Safe (M : Algebra Word) :
    Transfers M former limits (slice sourceBody 184 10) := by
  prove_bound_transfer capacity

private theorem sourceBodyLayout :
    slice sourceBody 80 4 ++ (slice sourceBody 84 25 ++ (slice sourceBody 109 35 ++ (slice sourceBody 144 20 ++ (slice sourceBody 164 20 ++ (slice sourceBody 184 10))))) = slice sourceBody 80 114 := by
  rw [adjacent sourceBody 164 20 10, adjacent sourceBody 144 20 30, adjacent sourceBody 109 35 50, adjacent sourceBody 84 25 85, adjacent sourceBody 80 4 110]

private theorem targetBodyLayout :
    slice targetBody 80 4 ++ (slice targetBody 84 25 ++ (slice targetBody 109 35 ++ (slice targetBody 144 20 ++ (slice targetBody 164 20 ++ (slice targetBody 184 10))))) = slice targetBody 80 114 := by
  rw [adjacent targetBody 164 20 10, adjacent targetBody 144 20 30, adjacent targetBody 109 35 50, adjacent targetBody 84 25 85, adjacent targetBody 80 4 110]

private theorem same : slice sourceBody 80 114 = slice targetBody 80 114 := by
  rw [← sourceBodyLayout, ← targetBodyLayout, block80, block84, block109, block144, block164, block184]

private theorem safe (M : Algebra Word) : Transfers M former limits (slice sourceBody 80 114) := by
  rw [← sourceBodyLayout]
  exact append (block80Safe M) (append (block84Safe M) (append (block109Safe M) (append (block144Safe M) (append (block164Safe M) ((block184Safe M))))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice sourceBody 80 114) s t) :
    Trace M limits (slice targetBody 80 114) s t :=
  pin ⟨ran.ran, trace M former limits _ (safe M) _ ran.safe⟩ same

#axiomsClean execute
theorem geometry (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice sourceBody 80 64) s t) :
    Trace M limits (slice targetBody 80 64) s t := by
  have left : slice sourceBody 80 4 ++ (slice sourceBody 84 25 ++ slice sourceBody 109 35) =
      slice sourceBody 80 64 := by
    rw [adjacent sourceBody 84 25 35, adjacent sourceBody 80 4 60]
  have right : slice targetBody 80 4 ++ (slice targetBody 84 25 ++ slice targetBody 109 35) =
      slice targetBody 80 64 := by
    rw [adjacent targetBody 84 25 35, adjacent targetBody 80 4 60]
  have same : slice sourceBody 80 64 = slice targetBody 80 64 := by
    rw [← left, ← right, block80, block84, block109]
  have safe : Transfers M former limits (slice sourceBody 80 64) := by
    rw [← left]
    exact append (block80Safe M) (append (block84Safe M) (block109Safe M))
  exact pin ⟨ran.ran, trace M former limits _ safe _ ran.safe⟩ same

#axiomsClean geometry
end Candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.SharedGeometry
