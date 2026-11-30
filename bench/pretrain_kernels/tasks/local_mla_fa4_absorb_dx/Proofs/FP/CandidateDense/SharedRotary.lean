import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateDense.HeadGradientAdd
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateDense.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateDense.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateDense.Slices
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.BackendAgreement
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDense

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 minus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
attribute [local irreducible] Transfers

private abbrev former := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
private abbrev limits := WitnessBounds.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody
private abbrev body := Kernels.candidate.surfaceBody
private abbrev slice (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count
private abbrev machine (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp.backend (withBf16Add (withBf16Negate rest))

private def ports : List RegionName :=
  ["candidate_vadd_14",
   "candidate_vadd_15",
   "candidate_vadd_16",
   "candidate_vadd_17",
   "candidate_vadd_18",
   "candidate_vadd_19",
   "candidate_vadd_20",
   "candidate_vbmm_20",
   "candidate_vbmm_21",
   "candidate_vmul_33",
   "candidate_vmul_34",
   "candidate_vmul_35",
   "candidate_vmul_36",
   "candidate_vmul_37",
   "candidate_vmul_38",
   "candidate_vmul_39",
   "candidate_vmul_40",
   "candidate_vneg",
   "candidate_vneg_1",
   "candidate_vslice_backward",
   "candidate_vslice_backward_1",
   "candidate_vslice_backward_2",
   "candidate_vslice_backward_3",
   "candidate_vsum_3"]

private theorem capacity (r : RegionName) (present : r ∈ ports) : former r = limits r := by
  have matched : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matched r present)

namespace Stage701

private theorem exactSource : slice donor 701 5 = slice body 701 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 701 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vbmm_20" 131072 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vbmm_21" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 701 5) s t ∧
      MemoryAs t "candidate_vadd_14" 131072 (fun _ => bf plus16) := by
  obtain ⟨t, wide, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage701.execute_zero rest s mem0 mem1
  have ran : Trace (machine rest) former (slice donor 701 5) s t :=
    Eq.mpr (congrArg (fun engine => Trace engine former (slice donor 701 5) s t)
      (local_mla_fa4_hd256_absorb_dx.BackendAgreement.candidate_models
        (withBf16Add (withBf16Negate rest)))) wide
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage701

namespace Stage706

private theorem exactSource : slice donor 706 5 = slice body 706 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 706 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 706 5) s t ∧
      MemoryAs t "candidate_vmul_33" 8192 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage706.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage706

namespace Stage711

private theorem exactSource : slice donor 711 5 = slice body 711 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 711 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 711 5) s t ∧
      MemoryAs t "candidate_vmul_34" 8192 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage711.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage711

namespace Stage716

private theorem exactSource : slice donor 716 5 = slice body 716 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 716 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 716 5) s t ∧
      MemoryAs t "candidate_vneg" 8192 (fun _ => bf minus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage716.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage716

namespace Stage721

private theorem exactSource : slice donor 721 5 = slice body 721 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 721 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vneg" 8192 (fun _ => bf minus16)) :
    ∃ t, Trace (machine rest) limits (slice body 721 5) s t ∧
      MemoryAs t "candidate_vmul_35" 8192 (fun _ => bf minus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage721.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage721

namespace Stage726

private theorem exactSource : slice donor 726 5 = slice body 726 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 726 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_34" 8192 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vmul_35" 8192 (fun _ => bf minus16)) :
    ∃ t, Trace (machine rest) limits (slice body 726 5) s t ∧
      MemoryAs t "candidate_vadd_15" 8192 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage726.execute_zero rest s mem0 mem1
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage726

namespace Stage731

private theorem exactSource : slice donor 731 5 = slice body 731 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 731 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 731 5) s t ∧
      MemoryAs t "candidate_vmul_36" 8192 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage731.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage731

namespace Stage736

private theorem exactSource : slice donor 736 5 = slice body 736 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 736 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_33" 8192 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vmul_36" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 736 5) s t ∧
      MemoryAs t "candidate_vadd_16" 8192 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage736.execute_zero rest s mem0 mem1
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage736

namespace Stage756

private theorem exactSource : slice donor 756 5 = slice body 756 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 756 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vneg_1" 65536 (fun _ => bf minus16)) :
    ∃ t, Trace (machine rest) limits (slice body 756 5) s t ∧
      MemoryAs t "candidate_vmul_39" 65536 (fun _ => bf minus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage756.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage756

namespace Stage761

private theorem exactSource : slice donor 761 5 = slice body 761 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 761 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_38" 65536 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vmul_39" 65536 (fun _ => bf minus16)) :
    ∃ t, Trace (machine rest) limits (slice body 761 5) s t ∧
      MemoryAs t "candidate_vadd_17" 65536 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage761.execute_zero rest s mem0 mem1
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage761

namespace Stage771

private theorem exactSource : slice donor 771 5 = slice body 771 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 771 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_37" 65536 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vmul_40" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 771 5) s t ∧
      MemoryAs t "candidate_vadd_18" 65536 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage771.execute_zero rest s mem0 mem1
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage771

namespace Stage776

private theorem exactSource : slice donor 776 5 = slice body 776 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 776 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_15" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 776 5) s t ∧
      MemoryAs t "candidate_vslice_backward" 16384 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage776.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage776

namespace Stage781

private theorem exactSource : slice donor 781 5 = slice body 781 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 781 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_16" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 781 5) s t ∧
      MemoryAs t "candidate_vslice_backward_1" 16384 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage781.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage781

namespace Stage786

private theorem exactSource : slice donor 786 5 = slice body 786 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 786 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vslice_backward" 16384 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 786 5) s t ∧
      MemoryAs t "candidate_vadd_19" 16384 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage786.execute_zero rest s mem0 mem1
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage786

namespace Stage791

private theorem exactSource : slice donor 791 5 = slice body 791 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 791 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_17" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 791 5) s t ∧
      MemoryAs t "candidate_vslice_backward_2" 131072 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage791.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage791

namespace Stage796

private theorem exactSource : slice donor 796 5 = slice body 796 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 796 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_18" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 796 5) s t ∧
      MemoryAs t "candidate_vslice_backward_3" 131072 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage796.execute_zero rest s mem0
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage796

namespace Stage801

private theorem exactSource : slice donor 801 5 = slice body 801 5 := rfl

private theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donor 801 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vslice_backward_2" 131072 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_3" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 801 5) s t ∧
      MemoryAs t "candidate_vadd_20" 131072 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage801.execute_zero rest s mem0 mem1
  have safe := trace (machine rest) former limits _ (bounded (machine rest)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ exactSource, readback⟩

#axiomsClean execute_zero
end Stage801

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDense
