import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.TailOriginalGradient
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.GradientPointsOriginal1
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.GradientPointsOriginal2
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

def gradientLane (e : Fin 16) : Fin 512 :=
  ⟨groupRow * 16 + e.val, by unfold groupRow; have := e.isLt; omega⟩

private theorem row_of_lane (e : Fin 16) : (gradientLane e).val / 16 = groupRow := by
  change (groupRow * 16 + e.val) / 16 = groupRow
  have := e.isLt
  omega

private theorem original_gradient_from_steps (rest : Algebra Word)
    (s56 s57 s58 s59 s60 s61 s62 s63 s64 s65 s66 : State Word)
    (link57 : s57 = (originalStage57 rest).finish s56)
    (link58 : s58 = (originalStage58 rest).finish s57)
    (link59 : s59 = (originalStage59 rest).finish s58)
    (link60 : s60 = (originalStage60 rest).finish s59)
    (link61 : s61 = (originalStage61 rest).finish s60)
    (link62 : s62 = (originalStage62 rest).finish s61)
    (link63 : s63 = (originalStage63 rest).finish s62)
    (link64 : s64 = (originalStage64 rest).finish s63)
    (link65 : s65 = (originalStage65 rest).finish s64)
    (link66 : s66 = (originalStage66 rest).finish s65)
    (sigmoidReady : ∀ e : Fin 16, s56.mem "vsigmoid_1" (gradientLane e).val = Cell.mk .real (store32 (sigmoid groupRow e.val)))
    (denominatorReady : s56.mem "vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)))
    (coefficientReady : ∀ e : Fin 16, s56.mem "vmul_18" (gradientLane e).val = Cell.mk .real (store32 (coefficient Bool.false e.val)))
    : ∀ e : Fin 16, s66.mem "out" (gradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.false e.val))) := by
  have value57 : ∀ e : Fin 16, s57.mem "vdiv_6" (gradientLane e).val = Cell.mk .real (store32 (firstQuotient e.val)) := by
    intro e
    apply observed_cell (originalStage57 rest) s56 s57 link57 "vdiv_6" (gradientLane e).val
    have read0 : ∀ e : Fin 16, s56.mem "vsigmoid_1" (gradientLane e).val = Cell.mk .real (store32 (sigmoid groupRow e.val)) := by
      intro e
      exact sigmoidReady e
    have read1 : s56.mem "vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)) := by
      exact denominatorReady
    have value := GradientPoints.original57_at rest s56 (gradientLane e)
      _ _
      (read0 e)
      (by simpa only [row_of_lane] using read1)
    simpa only [originalStage57, CertifiedStage.dense, firstQuotient] using value
  have value58 : ∀ e : Fin 16, s58.mem "vdiv_7" (gradientLane e).val = Cell.mk .real (store32 (secondQuotient e.val)) := by
    intro e
    apply observed_cell (originalStage58 rest) s57 s58 link58 "vdiv_7" (gradientLane e).val
    have read0 : ∀ e : Fin 16, s57.mem "vdiv_6" (gradientLane e).val = Cell.mk .real (store32 (firstQuotient e.val)) := by
      intro e
      exact value57 e
    have read1 : s57.mem "vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)) := by
      have kept57 := (kept_cell (originalStage57 rest) s56 s57 link57
        "vadd_1" groupRow (by change ("vadd_1" : RegionName) ≠ "vdiv_6"; decide)).trans (denominatorReady)
      exact kept57
    have value := GradientPoints.original58_at rest s57 (gradientLane e)
      _ _
      (read0 e)
      (by simpa only [row_of_lane] using read1)
    simpa only [originalStage58, CertifiedStage.dense, secondQuotient] using value
  have value59 : ∀ e : Fin 16, s59.mem "vneg" (gradientLane e).val = Cell.mk .real (store32 ((coefficient Bool.false e.val).neg)) := by
    intro e
    apply observed_cell (originalStage59 rest) s58 s59 link59 "vneg" (gradientLane e).val
    have read0 : ∀ e : Fin 16, s58.mem "vmul_18" (gradientLane e).val = Cell.mk .real (store32 (coefficient Bool.false e.val)) := by
      intro e
      have kept57 := (kept_cell (originalStage57 rest) s56 s57 link57
        "vmul_18" (gradientLane e).val (by change ("vmul_18" : RegionName) ≠ "vdiv_6"; decide)).trans (coefficientReady e)
      have kept58 := (kept_cell (originalStage58 rest) s57 s58 link58
        "vmul_18" (gradientLane e).val (by change ("vmul_18" : RegionName) ≠ "vdiv_7"; decide)).trans (kept57)
      exact kept58
    have value := GradientPoints.original59_at rest s58 (gradientLane e)
      _
      (read0 e)
    simpa only [originalStage59, CertifiedStage.dense] using value
  have value60 : ∀ e : Fin 16, s60.mem "vmul_19" (gradientLane e).val = Cell.mk .real (store32 (negativeTerm Bool.false e.val)) := by
    intro e
    apply observed_cell (originalStage60 rest) s59 s60 link60 "vmul_19" (gradientLane e).val
    have read0 : ∀ e : Fin 16, s59.mem "vneg" (gradientLane e).val = Cell.mk .real (store32 ((coefficient Bool.false e.val).neg)) := by
      intro e
      exact value59 e
    have read1 : ∀ e : Fin 16, s59.mem "vdiv_7" (gradientLane e).val = Cell.mk .real (store32 (secondQuotient e.val)) := by
      intro e
      have kept59 := (kept_cell (originalStage59 rest) s58 s59 link59
        "vdiv_7" (gradientLane e).val (by change ("vdiv_7" : RegionName) ≠ "vneg"; decide)).trans (value58 e)
      exact kept59
    have value := GradientPoints.original60_at rest s59 (gradientLane e)
      _ _
      (read0 e)
      (read1 e)
    simpa only [originalStage60, CertifiedStage.dense, negativeTerm] using value
  have value61 : ∀ e : Fin 16, s61.mem "vdiv_8" (gradientLane e).val = Cell.mk .real (store32 (directTerm Bool.false e.val)) := by
    intro e
    apply observed_cell (originalStage61 rest) s60 s61 link61 "vdiv_8" (gradientLane e).val
    have read0 : ∀ e : Fin 16, s60.mem "vmul_18" (gradientLane e).val = Cell.mk .real (store32 (coefficient Bool.false e.val)) := by
      intro e
      have kept57 := (kept_cell (originalStage57 rest) s56 s57 link57
        "vmul_18" (gradientLane e).val (by change ("vmul_18" : RegionName) ≠ "vdiv_6"; decide)).trans (coefficientReady e)
      have kept58 := (kept_cell (originalStage58 rest) s57 s58 link58
        "vmul_18" (gradientLane e).val (by change ("vmul_18" : RegionName) ≠ "vdiv_7"; decide)).trans (kept57)
      have kept59 := (kept_cell (originalStage59 rest) s58 s59 link59
        "vmul_18" (gradientLane e).val (by change ("vmul_18" : RegionName) ≠ "vneg"; decide)).trans (kept58)
      have kept60 := (kept_cell (originalStage60 rest) s59 s60 link60
        "vmul_18" (gradientLane e).val (by change ("vmul_18" : RegionName) ≠ "vmul_19"; decide)).trans (kept59)
      exact kept60
    have read1 : s60.mem "vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)) := by
      have kept57 := (kept_cell (originalStage57 rest) s56 s57 link57
        "vadd_1" groupRow (by change ("vadd_1" : RegionName) ≠ "vdiv_6"; decide)).trans (denominatorReady)
      have kept58 := (kept_cell (originalStage58 rest) s57 s58 link58
        "vadd_1" groupRow (by change ("vadd_1" : RegionName) ≠ "vdiv_7"; decide)).trans (kept57)
      have kept59 := (kept_cell (originalStage59 rest) s58 s59 link59
        "vadd_1" groupRow (by change ("vadd_1" : RegionName) ≠ "vneg"; decide)).trans (kept58)
      have kept60 := (kept_cell (originalStage60 rest) s59 s60 link60
        "vadd_1" groupRow (by change ("vadd_1" : RegionName) ≠ "vmul_19"; decide)).trans (kept59)
      exact kept60
    have value := GradientPoints.original61_at rest s60 (gradientLane e)
      _ _
      (read0 e)
      (by simpa only [row_of_lane] using read1)
    simpa only [originalStage61, CertifiedStage.dense, directTerm] using value
  have value62 : s62.mem "vsum_13" groupRow = Cell.mk .real (store32 (sum16 (negativeTerm Bool.false))) := by
    apply observed_cell (originalStage62 rest) s61 s62 link62 "vsum_13" groupRow
    have read0 : ∀ e : Fin 16, s61.mem "vmul_19" (gradientLane e).val = Cell.mk .real (store32 (negativeTerm Bool.false e.val)) := by
      intro e
      have kept61 := (kept_cell (originalStage61 rest) s60 s61 link61
        "vmul_19" (gradientLane e).val (by change ("vmul_19" : RegionName) ≠ "vdiv_8"; decide)).trans (value60 e)
      exact kept61
    let row : Fin 32 := ⟨groupRow, by decide⟩
    have value := GradientPoints.original62_at rest s61 row (negativeTerm Bool.false)
      (fun e => read0 e)
    simpa only [originalStage62, CertifiedStage.dense] using value
  have value63 : ∀ e : Fin 16, s63.mem "vadd_3" (gradientLane e).val = Cell.mk .real (store32 (combinedDerivative Bool.false e.val)) := by
    intro e
    apply observed_cell (originalStage63 rest) s62 s63 link63 "vadd_3" (gradientLane e).val
    have read0 : ∀ e : Fin 16, s62.mem "vdiv_8" (gradientLane e).val = Cell.mk .real (store32 (directTerm Bool.false e.val)) := by
      intro e
      have kept62 := (kept_cell (originalStage62 rest) s61 s62 link62
        "vdiv_8" (gradientLane e).val (by change ("vdiv_8" : RegionName) ≠ "vsum_13"; decide)).trans (value61 e)
      exact kept62
    have read1 : s62.mem "vsum_13" groupRow = Cell.mk .real (store32 (sum16 (negativeTerm Bool.false))) := by
      exact value62
    have value := GradientPoints.original63_at rest s62 (gradientLane e)
      _ _
      (read0 e)
      (by simpa only [row_of_lane] using read1)
    simpa only [originalStage63, CertifiedStage.dense, combinedDerivative] using value
  have value64 : ∀ e : Fin 16, s64.mem "vsigmoid_backward" (gradientLane e).val = Cell.mk .real (store32 (backwardValue Bool.false e.val)) := by
    intro e
    apply observed_cell (originalStage64 rest) s63 s64 link64 "vsigmoid_backward" (gradientLane e).val
    have read0 : ∀ e : Fin 16, s63.mem "vadd_3" (gradientLane e).val = Cell.mk .real (store32 (combinedDerivative Bool.false e.val)) := by
      intro e
      exact value63 e
    have read1 : ∀ e : Fin 16, s63.mem "vsigmoid_1" (gradientLane e).val = Cell.mk .real (store32 (sigmoid groupRow e.val)) := by
      intro e
      have kept57 := (kept_cell (originalStage57 rest) s56 s57 link57
        "vsigmoid_1" (gradientLane e).val (by change ("vsigmoid_1" : RegionName) ≠ "vdiv_6"; decide)).trans (sigmoidReady e)
      have kept58 := (kept_cell (originalStage58 rest) s57 s58 link58
        "vsigmoid_1" (gradientLane e).val (by change ("vsigmoid_1" : RegionName) ≠ "vdiv_7"; decide)).trans (kept57)
      have kept59 := (kept_cell (originalStage59 rest) s58 s59 link59
        "vsigmoid_1" (gradientLane e).val (by change ("vsigmoid_1" : RegionName) ≠ "vneg"; decide)).trans (kept58)
      have kept60 := (kept_cell (originalStage60 rest) s59 s60 link60
        "vsigmoid_1" (gradientLane e).val (by change ("vsigmoid_1" : RegionName) ≠ "vmul_19"; decide)).trans (kept59)
      have kept61 := (kept_cell (originalStage61 rest) s60 s61 link61
        "vsigmoid_1" (gradientLane e).val (by change ("vsigmoid_1" : RegionName) ≠ "vdiv_8"; decide)).trans (kept60)
      have kept62 := (kept_cell (originalStage62 rest) s61 s62 link62
        "vsigmoid_1" (gradientLane e).val (by change ("vsigmoid_1" : RegionName) ≠ "vsum_13"; decide)).trans (kept61)
      have kept63 := (kept_cell (originalStage63 rest) s62 s63 link63
        "vsigmoid_1" (gradientLane e).val (by change ("vsigmoid_1" : RegionName) ≠ "vadd_3"; decide)).trans (kept62)
      exact kept63
    have value := GradientPoints.original64_at rest s63 (gradientLane e)
      _ _
      (read0 e)
      (read1 e)
    simpa only [originalStage64, CertifiedStage.dense, backwardValue] using value
  have value65 : ∀ e : Fin 16, s65.mem "vto_copy_6" (gradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.false e.val))) := by
    intro e
    apply observed_cell (originalStage65 rest) s64 s65 link65 "vto_copy_6" (gradientLane e).val
    have read0 : ∀ e : Fin 16, s64.mem "vsigmoid_backward" (gradientLane e).val = Cell.mk .real (store32 (backwardValue Bool.false e.val)) := by
      intro e
      exact value64 e
    have value := GradientPoints.original65_at rest s64 (gradientLane e)
      _
      (read0 e)
    simpa only [originalStage65, CertifiedStage.dense] using value
  have value66 : ∀ e : Fin 16, s66.mem "out" (gradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.false e.val))) := by
    intro e
    apply observed_cell (originalStage66 rest) s65 s66 link66 "out" (gradientLane e).val
    have read0 : ∀ e : Fin 16, s65.mem "vto_copy_6" (gradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.false e.val))) := by
      intro e
      exact value65 e
    have value := GradientPoints.original66_at rest s65 (gradientLane e)
      _
      (read0 e)
    simpa only [originalStage66, CertifiedStage.dense] using value
  exact value66

theorem original_gradient (rest : Algebra Word) (s56 : State Word)
    (sigmoidReady : ∀ e : Fin 16, s56.mem "vsigmoid_1" (gradientLane e).val = Cell.mk .real (store32 (sigmoid groupRow e.val)))
    (denominatorReady : s56.mem "vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)))
    (coefficientReady : ∀ e : Fin 16, s56.mem "vmul_18" (gradientLane e).val = Cell.mk .real (store32 (coefficient Bool.false e.val)))
    : ∀ e : Fin 16, (execute (originalGradient rest) s56).mem "out" (gradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.false e.val))) := by
  let s57 := (originalStage57 rest).finish s56
  let s58 := (originalStage58 rest).finish s57
  let s59 := (originalStage59 rest).finish s58
  let s60 := (originalStage60 rest).finish s59
  let s61 := (originalStage61 rest).finish s60
  let s62 := (originalStage62 rest).finish s61
  let s63 := (originalStage63 rest).finish s62
  let s64 := (originalStage64 rest).finish s63
  let s65 := (originalStage65 rest).finish s64
  let s66 := (originalStage66 rest).finish s65
  have observed := original_gradient_from_steps rest s56 s57 s58 s59 s60 s61 s62 s63 s64 s65 s66
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl sigmoidReady denominatorReady coefficientReady
  have exactState : execute (originalGradient rest) s56 = s66 := by
    unfold originalGradient
    simp only [execute]
    dsimp only [s66, s65, s64, s63, s62, s61, s60, s59, s58, s57]
  let atState := fun (final : State Word) => ∀ e : Fin 16, final.mem "out" (gradientLane e).val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue (backwardValue Bool.false e.val)))
  exact Eq.mpr (congrArg atState exactState) observed

#axiomsClean original_gradient

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientValues
