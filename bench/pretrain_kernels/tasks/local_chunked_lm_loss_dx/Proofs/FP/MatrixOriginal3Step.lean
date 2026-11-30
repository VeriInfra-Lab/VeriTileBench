import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixOriginal3

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def resultOriginal3At (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  let a := prepareOriginal3 rest rows cols s
  workOriginal3 rest rows cols a.val (preparedOriginal3 rest rows cols s) |>.val

theorem matrix_runOriginal3At (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    run (model rest) (widthOriginal3 rows cols).surfaceBody s=some (resultOriginal3At rest rows cols s) := by
  rw [splitOriginal3,run_append,(prepareOriginal3 rest rows cols s).property]
  exact (workOriginal3 rest rows cols (prepareOriginal3 rest rows cols s).val
    (preparedOriginal3 rest rows cols s)).property

theorem frameOriginal3At (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (fitRows : rows≤320) (fitCols : cols≤1024) :
    ∀ (r : RegionName) (i : Nat), (r ≠ "vmm" ∨ 327680 ≤ i) →
      (resultOriginal3At rest rows cols s).mem r i = s.mem r i := by
  intro r i avoid
  have missed : r ≠ "vmm" ∨ ∀ u : TileIndex [rows,cols],
      u ∈ TileShape.allIndices [rows,cols] → i ≠ u.1.val*1024+u.2.1.val := by
    rcases avoid with other | beyond
    · exact Or.inl other
    · exact Or.inr (fun u _ => by
        have hr := u.1.isLt
        have hc := u.2.1.isLt
        omega)
  simp only [resultOriginal3At,workOriginal3]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm"
    (fun u => u.1.val*1024+u.2.1.val) _ _ r i missed _

attribute [local irreducible] prepareOriginal3 workOriginal3 in
theorem matrix_safeOriginal3At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤320) (colsFit : cols≤1024) (a : 20480≤b "input0")
    (w : 65536≤b "vmul") (o : 327680≤b "vmm") :
    WriteStep (model rest) b (widthOriginal3 rows cols).surfaceBody "vmm" 327680 s
      (resultOriginal3At rest rows cols s) := by
  let seed := prepareOriginal3 rest rows cols s
  have ready := preparedOriginal3 rest rows cols s
  let last := workOriginal3 rest rows cols seed.val ready
  have init : Trace (model rest) b (startOriginal3 rows cols) s seed.val :=
    ⟨seed.property,safePrepareOriginal3 rest rows cols s b⟩
  have used : Trace (model rest) b (bodyOriginal3 rows cols) seed.val last.val :=
    ⟨last.property,safeWorkOriginal3 rest rows cols seed.val ready b rowsFit colsFit a w o⟩
  have safe : Safety.traceSafeList (model rest) b (widthOriginal3 rows cols).surfaceBody s := by
    rw [splitOriginal3]
    exact (init.concat used).safe
  exact ⟨⟨matrix_runOriginal3At rest rows cols s,safe⟩,frameOriginal3At rest rows cols s rowsFit colsFit⟩

theorem matrixStepOriginal3 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    WriteStep (model rest) b original3.surfaceBody "vmm" 327680 s
      (resultOriginal3At rest 320 1024 s) := by
  rw [←widthOriginal3_exact]
  exact matrix_safeOriginal3At rest 320 1024 s b (by decide) (by decide)
    (fit "input0" 20480 (by decide)) (fit "vmul" 65536 (by decide)) (fit "vmm" 327680 (by decide))

#axiomsClean matrixStepOriginal3
end
end VeriTile.Triton.FP.ChunkedLM.DX
