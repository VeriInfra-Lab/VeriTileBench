import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixOriginal32

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def resultOriginal32At (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  let a := prepareOriginal32 rest rows cols s
  workOriginal32 rest rows cols a.val (preparedOriginal32 rest rows cols s) |>.val

theorem matrix_runOriginal32At (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    run (model rest) (widthOriginal32 rows cols).surfaceBody s=some (resultOriginal32At rest rows cols s) := by
  rw [splitOriginal32,run_append,(prepareOriginal32 rest rows cols s).property]
  exact (workOriginal32 rest rows cols (prepareOriginal32 rest rows cols s).val
    (preparedOriginal32 rest rows cols s)).property

theorem frameOriginal32At (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (fitRows : rows≤320) (fitCols : cols≤64) :
    ∀ (r : RegionName) (i : Nat), (r ≠ "vmm_1" ∨ 20480 ≤ i) →
      (resultOriginal32At rest rows cols s).mem r i = s.mem r i := by
  intro r i avoid
  have missed : r ≠ "vmm_1" ∨ ∀ u : TileIndex [rows,cols],
      u ∈ TileShape.allIndices [rows,cols] → i ≠ u.1.val*64+u.2.1.val := by
    rcases avoid with other | beyond
    · exact Or.inl other
    · exact Or.inr (fun u _ => by
        have hr := u.1.isLt
        have hc := u.2.1.isLt
        omega)
  simp only [resultOriginal32At,workOriginal32]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm_1"
    (fun u => u.1.val*64+u.2.1.val) _ _ r i missed _

attribute [local irreducible] prepareOriginal32 workOriginal32 in
theorem matrix_safeOriginal32At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤320) (colsFit : cols≤64) (a : 327680≤b "vto_copy_3")
    (w : 65536≤b "vmul") (o : 20480≤b "vmm_1") :
    WriteStep (model rest) b (widthOriginal32 rows cols).surfaceBody "vmm_1" 20480 s
      (resultOriginal32At rest rows cols s) := by
  let seed := prepareOriginal32 rest rows cols s
  have ready := preparedOriginal32 rest rows cols s
  let last := workOriginal32 rest rows cols seed.val ready
  have init : Trace (model rest) b (startOriginal32 rows cols) s seed.val :=
    ⟨seed.property,safePrepareOriginal32 rest rows cols s b⟩
  have used : Trace (model rest) b (bodyOriginal32 rows cols) seed.val last.val :=
    ⟨last.property,safeWorkOriginal32 rest rows cols seed.val ready b rowsFit colsFit a w o⟩
  have safe : Safety.traceSafeList (model rest) b (widthOriginal32 rows cols).surfaceBody s := by
    rw [splitOriginal32]
    exact (init.concat used).safe
  exact ⟨⟨matrix_runOriginal32At rest rows cols s,safe⟩,frameOriginal32At rest rows cols s rowsFit colsFit⟩

theorem matrixStepOriginal32 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    WriteStep (model rest) b original32.surfaceBody "vmm_1" 20480 s
      (resultOriginal32At rest 320 64 s) := by
  rw [←widthOriginal32_exact]
  exact matrix_safeOriginal32At rest 320 64 s b (by decide) (by decide)
    (fit "vto_copy_3" 327680 (by decide)) (fit "vmul" 65536 (by decide)) (fit "vmm_1" 20480 (by decide))

#axiomsClean matrixStepOriginal32
end
end VeriTile.Triton.FP.ChunkedLM.DX
