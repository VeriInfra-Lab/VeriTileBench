import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.Witness
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.OriginalForward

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

private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody
private abbrev actual := Kernels.original.surfaceBody
private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev segment (i n : Nat) := (donor.drop i).take n
private def ports : List RegionName := (["parameter0","vmul","parameter1","vmul_1","vadd","parameter2","vmul_2","parameter3","vmul_3","parameter4","vmul_4","vadd_1","parameter5","vmul_5","parameter6","vmul_6","vto_copy","vto_copy_1","vto_copy_2","vto_copy_3","vto_copy_4","vto_copy_5","vto_copy_6","parameter7","vmul_7","vto_copy_14","vtriu","vmasked_fill","input0","vmm","vto_copy_18","vpow_1","vmean","vadd_2","vrsqrt","vmul_8","vmul_9","vto_copy_19","vmm_1","vmm_2","vto_copy_20","vpow_2","vmean_1","vadd_3","vrsqrt_1","vmul_10","vmul_11","vto_copy_21","vmm_3","vmul_12","vmul_13","vsub","vmul_14","vmul_15","vadd_4","vcat","vmul_16","vmul_17","vsub_1","vmul_18","vmul_19","vadd_5","vcat_1","vcat_2","vcat_3","vbmm","vmul_20","vadd_6","vcat_4","vto_copy_22","vsoftmax","vto_copy_23"] : List String).map fun s => ⟨s⟩

private theorem capacity (r : RegionName) (here : r ∈ ports) : former r = limits r := by
  have checked : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r here)

private theorem same_source : donor.take 307 = actual.take 307 := rfl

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

private theorem bounds300 (M : Algebra Word) : Transfers M former limits (segment 300 7) := by
  prove_bound_transfer capacity

private theorem bounded (M : Algebra Word) : Transfers M former limits (donor.take 307) := by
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
  have last : Transfers M former limits (donor.take (300+7)) := by
    rw [List.take_add]
    exact append h285 (bounds300 M)
  exact last

abbrev backend (rest : Algebra Word) := local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model rest

theorem transport {M : Algebra Word} {s t : State Word}
    (initialRun : Trace M former (donor.take 307) s t) :
    Trace M limits (actual.take 307) s t :=
  same_source ▸ (show Trace M limits (donor.take 307) s t from
    ⟨initialRun.ran, trace M former limits _ (bounded M) s initialRun.safe⟩)

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.OriginalForward
