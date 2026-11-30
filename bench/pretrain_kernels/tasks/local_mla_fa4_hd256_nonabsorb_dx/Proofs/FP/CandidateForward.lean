import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Witness
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateForward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (tokens queryProjection keyProjection queryHeads keyHeads projectionModel)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
attribute [local irreducible] Transfers

private abbrev donor := local_mla_fa4_hd256_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev actual := Kernels.candidate.surfaceBody
private abbrev former := FP.HD256NonAbsorbScore.bounds
private abbrev limits := WitnessInput.bounds
private abbrev segment (i n : Nat) := (donor.drop i).take n
private def ports : List RegionName := (["parameter0","candidate_vmul","parameter1","candidate_vmul_1","candidate_vadd","parameter2","candidate_vmul_2","parameter3","candidate_vmul_3","parameter4","candidate_vmul_4","candidate_vadd_1","parameter5","candidate_vmul_5","parameter6","candidate_vmul_6","candidate_vto_copy","candidate_vto_copy_1","candidate_vto_copy_2","candidate_vto_copy_3","candidate_vto_copy_4","candidate_vto_copy_5","candidate_vto_copy_6","input0","candidate_vmm","candidate_vto_copy_16","candidate_vpow_1","candidate_vmean","candidate_vadd_2","candidate_vrsqrt","candidate_vmul_7","candidate_vmul_8","candidate_vto_copy_17","candidate_vmm_1","candidate_vmm_2","candidate_vto_copy_18","candidate_vpow_2","candidate_vmean_1","candidate_vadd_3","candidate_vrsqrt_1","candidate_vmul_9","candidate_vmul_10","candidate_vto_copy_19","candidate_vmul_11","candidate_vmul_12","candidate_vsub","candidate_vmul_13","candidate_vmul_14","candidate_vadd_4","candidate_vcat","candidate_vmul_15","candidate_vmul_16","candidate_vsub_1","candidate_vmul_17","candidate_vmul_18","candidate_vadd_5","candidate_vcat_1","candidate_vbmm","candidate_vbmm_1","candidate_vcat_2","candidate_vcat_3","candidate_vto_copy_20","candidate_vto_copy_21","candidate_vbmm_2","candidate_vmul_19","candidate_vadd_6","candidate_vsub_2","candidate_vgt","candidate_vmasked_fill_2","candidate_vsoftmax","candidate_vto_copy_22"] : List String).map fun s => ⟨s⟩

private theorem capacity (r : RegionName) (here : r ∈ ports) : former r = limits r := by
  have checked : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r here)

private theorem same_source : donor.take 326 = actual.take 326 := rfl

private theorem bounds0 (M : Algebra Word) : Transfers M former limits (segment 0 15) := by
  prove_bound_transfer capacity

private theorem bounds15 (M : Algebra Word) : Transfers M former limits (segment 15 15) := by
  prove_bound_transfer capacity

private theorem bounds30 (M : Algebra Word) : Transfers M former limits (segment 30 15) := by
  prove_bound_transfer capacity

private theorem bounds45 (M : Algebra Word) : Transfers M former limits (segment 45 15) := by
  prove_bound_transfer capacity

private theorem bounds60 (M : Algebra Word) : Transfers M former limits (segment 60 15) := by
  prove_bound_transfer capacity

private theorem bounds75 (M : Algebra Word) : Transfers M former limits (segment 75 15) := by
  prove_bound_transfer capacity

private theorem bounds90 (M : Algebra Word) : Transfers M former limits (segment 90 15) := by
  prove_bound_transfer capacity

private theorem bounds105 (M : Algebra Word) : Transfers M former limits (segment 105 15) := by
  prove_bound_transfer capacity

private theorem bounds120 (M : Algebra Word) : Transfers M former limits (segment 120 15) := by
  prove_bound_transfer capacity

private theorem bounds135 (M : Algebra Word) : Transfers M former limits (segment 135 15) := by
  prove_bound_transfer capacity

private theorem bounds150 (M : Algebra Word) : Transfers M former limits (segment 150 15) := by
  prove_bound_transfer capacity

private theorem bounds165 (M : Algebra Word) : Transfers M former limits (segment 165 15) := by
  prove_bound_transfer capacity

private theorem bounds180 (M : Algebra Word) : Transfers M former limits (segment 180 15) := by
  prove_bound_transfer capacity

private theorem bounds195 (M : Algebra Word) : Transfers M former limits (segment 195 15) := by
  prove_bound_transfer capacity

private theorem bounds210 (M : Algebra Word) : Transfers M former limits (segment 210 15) := by
  prove_bound_transfer capacity

private theorem bounds225 (M : Algebra Word) : Transfers M former limits (segment 225 15) := by
  prove_bound_transfer capacity

private theorem bounds240 (M : Algebra Word) : Transfers M former limits (segment 240 15) := by
  prove_bound_transfer capacity

private theorem bounds255 (M : Algebra Word) : Transfers M former limits (segment 255 15) := by
  prove_bound_transfer capacity

private theorem bounds270 (M : Algebra Word) : Transfers M former limits (segment 270 15) := by
  prove_bound_transfer capacity

private theorem bounds285 (M : Algebra Word) : Transfers M former limits (segment 285 15) := by
  prove_bound_transfer capacity

private theorem bounds300 (M : Algebra Word) : Transfers M former limits (segment 300 15) := by
  prove_bound_transfer capacity

private theorem bounds315 (M : Algebra Word) : Transfers M former limits (segment 315 11) := by
  prove_bound_transfer capacity

private theorem bounded (M : Algebra Word) : Transfers M former limits (donor.take 326) := by
  have h0 : Transfers M former limits (donor.take 15) := bounds0 M
  have h15 : Transfers M former limits (donor.take (15+15)) := by
    rw [List.take_add]
    exact append h0 (bounds15 M)
  have h30 : Transfers M former limits (donor.take (30+15)) := by
    rw [List.take_add]
    exact append h15 (bounds30 M)
  have h45 : Transfers M former limits (donor.take (45+15)) := by
    rw [List.take_add]
    exact append h30 (bounds45 M)
  have h60 : Transfers M former limits (donor.take (60+15)) := by
    rw [List.take_add]
    exact append h45 (bounds60 M)
  have h75 : Transfers M former limits (donor.take (75+15)) := by
    rw [List.take_add]
    exact append h60 (bounds75 M)
  have h90 : Transfers M former limits (donor.take (90+15)) := by
    rw [List.take_add]
    exact append h75 (bounds90 M)
  have h105 : Transfers M former limits (donor.take (105+15)) := by
    rw [List.take_add]
    exact append h90 (bounds105 M)
  have h120 : Transfers M former limits (donor.take (120+15)) := by
    rw [List.take_add]
    exact append h105 (bounds120 M)
  have h135 : Transfers M former limits (donor.take (135+15)) := by
    rw [List.take_add]
    exact append h120 (bounds135 M)
  have h150 : Transfers M former limits (donor.take (150+15)) := by
    rw [List.take_add]
    exact append h135 (bounds150 M)
  have h165 : Transfers M former limits (donor.take (165+15)) := by
    rw [List.take_add]
    exact append h150 (bounds165 M)
  have h180 : Transfers M former limits (donor.take (180+15)) := by
    rw [List.take_add]
    exact append h165 (bounds180 M)
  have h195 : Transfers M former limits (donor.take (195+15)) := by
    rw [List.take_add]
    exact append h180 (bounds195 M)
  have h210 : Transfers M former limits (donor.take (210+15)) := by
    rw [List.take_add]
    exact append h195 (bounds210 M)
  have h225 : Transfers M former limits (donor.take (225+15)) := by
    rw [List.take_add]
    exact append h210 (bounds225 M)
  have h240 : Transfers M former limits (donor.take (240+15)) := by
    rw [List.take_add]
    exact append h225 (bounds240 M)
  have h255 : Transfers M former limits (donor.take (255+15)) := by
    rw [List.take_add]
    exact append h240 (bounds255 M)
  have h270 : Transfers M former limits (donor.take (270+15)) := by
    rw [List.take_add]
    exact append h255 (bounds270 M)
  have h285 : Transfers M former limits (donor.take (285+15)) := by
    rw [List.take_add]
    exact append h270 (bounds285 M)
  have h300 : Transfers M former limits (donor.take (300+15)) := by
    rw [List.take_add]
    exact append h285 (bounds300 M)
  have h315 : Transfers M former limits (donor.take (315+11)) := by
    rw [List.take_add]
    exact append h300 (bounds315 M)
  exact h315

abbrev backend (rest : Algebra Word) := projectionModel (witnessRest rest)

theorem transport {M : Algebra Word} {s t : State Word}
    (initialRun : Trace M former (donor.take 326) s t) :
    Trace M limits (actual.take 326) s t :=
  same_source ▸ (show Trace M limits (donor.take 326) s t from
    ⟨initialRun.ran, trace M former limits _ (bounded M) s initialRun.safe⟩)

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateForward
