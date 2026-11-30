import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.TailCandidateGradient
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.GradientPointsCandidate1
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.GradientPointsCandidate2
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.GradientRowSum
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.WitnessMath

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientValues
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 store16)
open CounterexampleWords (F32 sigmoid coefficient sum16)
open CertifiedStage (kept_cell observed_cell execute)
open Tail WitnessMath

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private def candidateGradientLane (e : Fin 16) : Fin 512 :=
  ⟨groupRow * 16 + e.val, by unfold groupRow; have := e.isLt; omega⟩

private theorem candidate_row_of_lane (e : Fin 16) : (candidateGradientLane e).val / 16 = groupRow := by
  change (groupRow * 16 + e.val) / 16 = groupRow
  have := e.isLt
  omega

private theorem candidate_gradient_from_steps (rest : Algebra Word)
    (s52 s53 s54 s55 s56 s57 s58 s59 s60 s61 s62 : State Word)
    (link53 : s53 = (candidateStage53 rest).finish s52)
    (link54 : s54 = (candidateStage54 rest).finish s53)
    (link55 : s55 = (candidateStage55 rest).finish s54)
    (link56 : s56 = (candidateStage56 rest).finish s55)
    (link57 : s57 = (candidateStage57 rest).finish s56)
    (link58 : s58 = (candidateStage58 rest).finish s57)
    (link59 : s59 = (candidateStage59 rest).finish s58)
    (link60 : s60 = (candidateStage60 rest).finish s59)
    (link61 : s61 = (candidateStage61 rest).finish s60)
    (link62 : s62 = (candidateStage62 rest).finish s61)
    (sigmoidReady : ∀ e : Fin 16, s52.mem "candidate_vsigmoid_1" (candidateGradientLane e).val = Cell.mk .real (store32 (sigmoid groupRow e.val)))
    (denominatorReady : s52.mem "candidate_vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)))
    (coefficientReady : ∀ e : Fin 16, s52.mem "candidate_vmul_16" (candidateGradientLane e).val = Cell.mk .real (store32 (coefficient Bool.true e.val)))
    : ∀ e : Fin 16, s62.mem "out" (candidateGradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.true e.val))) := by
  have value53 : ∀ e : Fin 16, s53.mem "candidate_vdiv_2" (candidateGradientLane e).val = Cell.mk .real (store32 (firstQuotient e.val)) := by
    intro e
    apply observed_cell (candidateStage53 rest) s52 s53 link53 "candidate_vdiv_2" (candidateGradientLane e).val
    have read0 : ∀ e : Fin 16, s52.mem "candidate_vsigmoid_1" (candidateGradientLane e).val = Cell.mk .real (store32 (sigmoid groupRow e.val)) := by
      intro e
      exact sigmoidReady e
    have read1 : s52.mem "candidate_vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)) := by
      exact denominatorReady
    have value := GradientPoints.candidate53_at rest s52 (candidateGradientLane e)
      _ _
      (read0 e)
      (by simpa only [candidate_row_of_lane] using read1)
    simpa only [candidateStage53, CertifiedStage.dense, firstQuotient] using value
  have value54 : ∀ e : Fin 16, s54.mem "candidate_vdiv_3" (candidateGradientLane e).val = Cell.mk .real (store32 (secondQuotient e.val)) := by
    intro e
    apply observed_cell (candidateStage54 rest) s53 s54 link54 "candidate_vdiv_3" (candidateGradientLane e).val
    have read0 : ∀ e : Fin 16, s53.mem "candidate_vdiv_2" (candidateGradientLane e).val = Cell.mk .real (store32 (firstQuotient e.val)) := by
      intro e
      exact value53 e
    have read1 : s53.mem "candidate_vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)) := by
      have kept53 := (kept_cell (candidateStage53 rest) s52 s53 link53
        "candidate_vadd_1" groupRow (by change ("candidate_vadd_1" : RegionName) ≠ "candidate_vdiv_2"; decide)).trans (denominatorReady)
      exact kept53
    have value := GradientPoints.candidate54_at rest s53 (candidateGradientLane e)
      _ _
      (read0 e)
      (by simpa only [candidate_row_of_lane] using read1)
    simpa only [candidateStage54, CertifiedStage.dense, secondQuotient] using value
  have value55 : ∀ e : Fin 16, s55.mem "candidate_vneg" (candidateGradientLane e).val = Cell.mk .real (store32 ((coefficient Bool.true e.val).neg)) := by
    intro e
    apply observed_cell (candidateStage55 rest) s54 s55 link55 "candidate_vneg" (candidateGradientLane e).val
    have read0 : ∀ e : Fin 16, s54.mem "candidate_vmul_16" (candidateGradientLane e).val = Cell.mk .real (store32 (coefficient Bool.true e.val)) := by
      intro e
      have kept53 := (kept_cell (candidateStage53 rest) s52 s53 link53
        "candidate_vmul_16" (candidateGradientLane e).val (by change ("candidate_vmul_16" : RegionName) ≠ "candidate_vdiv_2"; decide)).trans (coefficientReady e)
      have kept54 := (kept_cell (candidateStage54 rest) s53 s54 link54
        "candidate_vmul_16" (candidateGradientLane e).val (by change ("candidate_vmul_16" : RegionName) ≠ "candidate_vdiv_3"; decide)).trans (kept53)
      exact kept54
    have value := GradientPoints.candidate55_at rest s54 (candidateGradientLane e)
      _
      (read0 e)
    simpa only [candidateStage55, CertifiedStage.dense] using value
  have value56 : ∀ e : Fin 16, s56.mem "candidate_vmul_17" (candidateGradientLane e).val = Cell.mk .real (store32 (negativeTerm Bool.true e.val)) := by
    intro e
    apply observed_cell (candidateStage56 rest) s55 s56 link56 "candidate_vmul_17" (candidateGradientLane e).val
    have read0 : ∀ e : Fin 16, s55.mem "candidate_vneg" (candidateGradientLane e).val = Cell.mk .real (store32 ((coefficient Bool.true e.val).neg)) := by
      intro e
      exact value55 e
    have read1 : ∀ e : Fin 16, s55.mem "candidate_vdiv_3" (candidateGradientLane e).val = Cell.mk .real (store32 (secondQuotient e.val)) := by
      intro e
      have kept55 := (kept_cell (candidateStage55 rest) s54 s55 link55
        "candidate_vdiv_3" (candidateGradientLane e).val (by change ("candidate_vdiv_3" : RegionName) ≠ "candidate_vneg"; decide)).trans (value54 e)
      exact kept55
    have value := GradientPoints.candidate56_at rest s55 (candidateGradientLane e)
      _ _
      (read0 e)
      (read1 e)
    simpa only [candidateStage56, CertifiedStage.dense, negativeTerm] using value
  have value57 : ∀ e : Fin 16, s57.mem "candidate_vdiv_4" (candidateGradientLane e).val = Cell.mk .real (store32 (directTerm Bool.true e.val)) := by
    intro e
    apply observed_cell (candidateStage57 rest) s56 s57 link57 "candidate_vdiv_4" (candidateGradientLane e).val
    have read0 : ∀ e : Fin 16, s56.mem "candidate_vmul_16" (candidateGradientLane e).val = Cell.mk .real (store32 (coefficient Bool.true e.val)) := by
      intro e
      have kept53 := (kept_cell (candidateStage53 rest) s52 s53 link53
        "candidate_vmul_16" (candidateGradientLane e).val (by change ("candidate_vmul_16" : RegionName) ≠ "candidate_vdiv_2"; decide)).trans (coefficientReady e)
      have kept54 := (kept_cell (candidateStage54 rest) s53 s54 link54
        "candidate_vmul_16" (candidateGradientLane e).val (by change ("candidate_vmul_16" : RegionName) ≠ "candidate_vdiv_3"; decide)).trans (kept53)
      have kept55 := (kept_cell (candidateStage55 rest) s54 s55 link55
        "candidate_vmul_16" (candidateGradientLane e).val (by change ("candidate_vmul_16" : RegionName) ≠ "candidate_vneg"; decide)).trans (kept54)
      have kept56 := (kept_cell (candidateStage56 rest) s55 s56 link56
        "candidate_vmul_16" (candidateGradientLane e).val (by change ("candidate_vmul_16" : RegionName) ≠ "candidate_vmul_17"; decide)).trans (kept55)
      exact kept56
    have read1 : s56.mem "candidate_vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)) := by
      have kept53 := (kept_cell (candidateStage53 rest) s52 s53 link53
        "candidate_vadd_1" groupRow (by change ("candidate_vadd_1" : RegionName) ≠ "candidate_vdiv_2"; decide)).trans (denominatorReady)
      have kept54 := (kept_cell (candidateStage54 rest) s53 s54 link54
        "candidate_vadd_1" groupRow (by change ("candidate_vadd_1" : RegionName) ≠ "candidate_vdiv_3"; decide)).trans (kept53)
      have kept55 := (kept_cell (candidateStage55 rest) s54 s55 link55
        "candidate_vadd_1" groupRow (by change ("candidate_vadd_1" : RegionName) ≠ "candidate_vneg"; decide)).trans (kept54)
      have kept56 := (kept_cell (candidateStage56 rest) s55 s56 link56
        "candidate_vadd_1" groupRow (by change ("candidate_vadd_1" : RegionName) ≠ "candidate_vmul_17"; decide)).trans (kept55)
      exact kept56
    have value := GradientPoints.candidate57_at rest s56 (candidateGradientLane e)
      _ _
      (read0 e)
      (by simpa only [candidate_row_of_lane] using read1)
    simpa only [candidateStage57, CertifiedStage.dense, directTerm] using value
  have value58 : s58.mem "candidate_vsum_13" groupRow = Cell.mk .real (store32 (sum16 (negativeTerm Bool.true))) := by
    apply observed_cell (candidateStage58 rest) s57 s58 link58 "candidate_vsum_13" groupRow
    have read0 : ∀ e : Fin 16, s57.mem "candidate_vmul_17" (candidateGradientLane e).val = Cell.mk .real (store32 (negativeTerm Bool.true e.val)) := by
      intro e
      have kept57 := (kept_cell (candidateStage57 rest) s56 s57 link57
        "candidate_vmul_17" (candidateGradientLane e).val (by change ("candidate_vmul_17" : RegionName) ≠ "candidate_vdiv_4"; decide)).trans (value56 e)
      exact kept57
    let row : Fin 32 := ⟨groupRow, by decide⟩
    have value := GradientPoints.candidate58_at rest s57 row (negativeTerm Bool.true)
      (fun e => read0 e)
    simpa only [candidateStage58, CertifiedStage.dense] using value
  have value59 : ∀ e : Fin 16, s59.mem "candidate_vadd_3" (candidateGradientLane e).val = Cell.mk .real (store32 (combinedDerivative Bool.true e.val)) := by
    intro e
    apply observed_cell (candidateStage59 rest) s58 s59 link59 "candidate_vadd_3" (candidateGradientLane e).val
    have read0 : ∀ e : Fin 16, s58.mem "candidate_vdiv_4" (candidateGradientLane e).val = Cell.mk .real (store32 (directTerm Bool.true e.val)) := by
      intro e
      have kept58 := (kept_cell (candidateStage58 rest) s57 s58 link58
        "candidate_vdiv_4" (candidateGradientLane e).val (by change ("candidate_vdiv_4" : RegionName) ≠ "candidate_vsum_13"; decide)).trans (value57 e)
      exact kept58
    have read1 : s58.mem "candidate_vsum_13" groupRow = Cell.mk .real (store32 (sum16 (negativeTerm Bool.true))) := by
      exact value58
    have value := GradientPoints.candidate59_at rest s58 (candidateGradientLane e)
      _ _
      (read0 e)
      (by simpa only [candidate_row_of_lane] using read1)
    simpa only [candidateStage59, CertifiedStage.dense, combinedDerivative] using value
  have value60 : ∀ e : Fin 16, s60.mem "candidate_vsigmoid_backward" (candidateGradientLane e).val = Cell.mk .real (store32 (backwardValue Bool.true e.val)) := by
    intro e
    apply observed_cell (candidateStage60 rest) s59 s60 link60 "candidate_vsigmoid_backward" (candidateGradientLane e).val
    have read0 : ∀ e : Fin 16, s59.mem "candidate_vadd_3" (candidateGradientLane e).val = Cell.mk .real (store32 (combinedDerivative Bool.true e.val)) := by
      intro e
      exact value59 e
    have read1 : ∀ e : Fin 16, s59.mem "candidate_vsigmoid_1" (candidateGradientLane e).val = Cell.mk .real (store32 (sigmoid groupRow e.val)) := by
      intro e
      have kept53 := (kept_cell (candidateStage53 rest) s52 s53 link53
        "candidate_vsigmoid_1" (candidateGradientLane e).val (by change ("candidate_vsigmoid_1" : RegionName) ≠ "candidate_vdiv_2"; decide)).trans (sigmoidReady e)
      have kept54 := (kept_cell (candidateStage54 rest) s53 s54 link54
        "candidate_vsigmoid_1" (candidateGradientLane e).val (by change ("candidate_vsigmoid_1" : RegionName) ≠ "candidate_vdiv_3"; decide)).trans (kept53)
      have kept55 := (kept_cell (candidateStage55 rest) s54 s55 link55
        "candidate_vsigmoid_1" (candidateGradientLane e).val (by change ("candidate_vsigmoid_1" : RegionName) ≠ "candidate_vneg"; decide)).trans (kept54)
      have kept56 := (kept_cell (candidateStage56 rest) s55 s56 link56
        "candidate_vsigmoid_1" (candidateGradientLane e).val (by change ("candidate_vsigmoid_1" : RegionName) ≠ "candidate_vmul_17"; decide)).trans (kept55)
      have kept57 := (kept_cell (candidateStage57 rest) s56 s57 link57
        "candidate_vsigmoid_1" (candidateGradientLane e).val (by change ("candidate_vsigmoid_1" : RegionName) ≠ "candidate_vdiv_4"; decide)).trans (kept56)
      have kept58 := (kept_cell (candidateStage58 rest) s57 s58 link58
        "candidate_vsigmoid_1" (candidateGradientLane e).val (by change ("candidate_vsigmoid_1" : RegionName) ≠ "candidate_vsum_13"; decide)).trans (kept57)
      have kept59 := (kept_cell (candidateStage59 rest) s58 s59 link59
        "candidate_vsigmoid_1" (candidateGradientLane e).val (by change ("candidate_vsigmoid_1" : RegionName) ≠ "candidate_vadd_3"; decide)).trans (kept58)
      exact kept59
    have value := GradientPoints.candidate60_at rest s59 (candidateGradientLane e)
      _ _
      (read0 e)
      (read1 e)
    simpa only [candidateStage60, CertifiedStage.dense, backwardValue] using value
  have value61 : ∀ e : Fin 16, s61.mem "candidate_vto_copy_6" (candidateGradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.true e.val))) := by
    intro e
    apply observed_cell (candidateStage61 rest) s60 s61 link61 "candidate_vto_copy_6" (candidateGradientLane e).val
    have read0 : ∀ e : Fin 16, s60.mem "candidate_vsigmoid_backward" (candidateGradientLane e).val = Cell.mk .real (store32 (backwardValue Bool.true e.val)) := by
      intro e
      exact value60 e
    have value := GradientPoints.candidate61_at rest s60 (candidateGradientLane e)
      _
      (read0 e)
    simpa only [candidateStage61, CertifiedStage.dense] using value
  have value62 : ∀ e : Fin 16, s62.mem "out" (candidateGradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.true e.val))) := by
    intro e
    apply observed_cell (candidateStage62 rest) s61 s62 link62 "out" (candidateGradientLane e).val
    have read0 : ∀ e : Fin 16, s61.mem "candidate_vto_copy_6" (candidateGradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.true e.val))) := by
      intro e
      exact value61 e
    have value := GradientPoints.candidate62_at rest s61 (candidateGradientLane e)
      _
      (read0 e)
    simpa only [candidateStage62, CertifiedStage.dense] using value
  exact value62

theorem candidate_gradient (rest : Algebra Word) (s52 : State Word)
    (sigmoidReady : ∀ e : Fin 16, s52.mem "candidate_vsigmoid_1" (candidateGradientLane e).val = Cell.mk .real (store32 (sigmoid groupRow e.val)))
    (denominatorReady : s52.mem "candidate_vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)))
    (coefficientReady : ∀ e : Fin 16, s52.mem "candidate_vmul_16" (candidateGradientLane e).val = Cell.mk .real (store32 (coefficient Bool.true e.val)))
    : ∀ e : Fin 16, (execute (candidateGradient rest) s52).mem "out" (candidateGradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.true e.val))) := by
  let s53 := (candidateStage53 rest).finish s52
  let s54 := (candidateStage54 rest).finish s53
  let s55 := (candidateStage55 rest).finish s54
  let s56 := (candidateStage56 rest).finish s55
  let s57 := (candidateStage57 rest).finish s56
  let s58 := (candidateStage58 rest).finish s57
  let s59 := (candidateStage59 rest).finish s58
  let s60 := (candidateStage60 rest).finish s59
  let s61 := (candidateStage61 rest).finish s60
  let s62 := (candidateStage62 rest).finish s61
  have observed := candidate_gradient_from_steps rest s52 s53 s54 s55 s56 s57 s58 s59 s60 s61 s62
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl sigmoidReady denominatorReady coefficientReady
  have exactState : execute (candidateGradient rest) s52 = s62 := by
    unfold candidateGradient
    simp only [execute]
    dsimp only [s62, s61, s60, s59, s58, s57, s56, s55, s54, s53]
  let atState := fun (final : State Word) => ∀ e : Fin 16, final.mem "out" (candidateGradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.true e.val)))
  exact Eq.mpr (congrArg atState exactState) observed

#axiomsClean candidate_gradient

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientValues
