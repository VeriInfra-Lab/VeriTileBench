import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Original27MatrixWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 19000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem matrixFrameOriginal27 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal27 rows cols s) (colsFit : cols≤2048) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"vmm_1" ∨ 524288≤off) :
    (workOriginal27 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workOriginal27]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm_1"
    (fun j=> j.1.val*2048+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*2048+j.2.1.val
      omega)) _

private theorem prepareOriginal27_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepareOriginal27 rest rows cols s).val.mem = s.mem := rfl

#axiomsClean matrixFrameOriginal27
#axiomsClean prepareOriginal27_mem

private def queryProjectionResult (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  (workOriginal27 rest rows cols (prepareOriginal27 rest rows cols s).val
    (preparedOriginal27 rest rows cols s)).val

attribute [local irreducible] prepareOriginal27 workOriginal27 in
private theorem queryProjection_trace (rest : Algebra Word) (rows cols : Nat)
    (b : RegionName → Nat) (s : State Word) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 2048)
    (leftFit : 65536 ≤ b "vto_copy_17") (rightFit : 524288 ≤ b "vto_copy_2")
    (resultFit : 524288 ≤ b "vmm_1") :
    Trace (projectionModel rest) b (widthOriginal27 rows cols).surfaceBody s
      (queryProjectionResult rest rows cols s) := by
  let initial := prepareOriginal27 rest rows cols s
  let ready := preparedOriginal27 rest rows cols s
  let work := workOriginal27 rest rows cols initial.val ready
  have first : Trace (projectionModel rest) b (startOriginal27 rows cols) s initial.val :=
    ⟨initial.property, safePrepareOriginal27 rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyOriginal27 rows cols) initial.val work.val :=
    ⟨work.property, safeWorkOriginal27 rest rows cols initial.val ready b
      rowsFit colsFit leftFit rightFit resultFit⟩
  rw [splitOriginal27]
  exact first.concat last

#axiomsClean queryProjection_trace

attribute [local irreducible] prepareOriginal27 workOriginal27 in
private theorem queryProjection_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 2048) (r : RegionName) (off : Nat)
    (outside : r ≠ "vmm_1" ∨ 524288 ≤ off) :
    (queryProjectionResult rest rows cols s).mem r off = s.mem r off := by
  let initial : State Word := (prepareOriginal27 rest rows cols s).val
  let axes : AxesOriginal27 rows cols initial := preparedOriginal27 rest rows cols s
  let final : State Word := (workOriginal27 rest rows cols initial axes).val
  change final.mem r off = s.mem r off
  have kept : final.mem r off = initial.mem r off :=
    matrixFrameOriginal27 rest rows cols initial axes colsFit rowsFit r off outside
  have before : initial.mem r off = s.mem r off :=
    congrArg (fun mem : RegionName → Nat → Cell Word => mem r off)
      (prepareOriginal27_mem rest rows cols s)
  exact kept.trans before

#axiomsClean queryProjection_frame

attribute [local irreducible] prepareOriginal27 workOriginal27 in
private theorem queryProjection_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "vto_copy_17" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "vto_copy_2" 524288
      (fun a => bf (if a / 256 % 256 = 0 ∧ a % 256 = 0 then queryWord else plus16))) :
    MemoryAs (queryProjectionResult rest rows 2048 s) "vmm_1" (rows * 2048)
      (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))) := by
  let initial : State Word := (prepareOriginal27 rest rows 2048 s).val
  have mem : initial.mem = s.mem := prepareOriginal27_mem rest rows 2048 s
  have newLeft : MemoryAs initial "vto_copy_17" 65536 (fun _ => bf one16) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  have newRight : MemoryAs initial "vto_copy_2" 524288
      (fun a => bf (if a / 256 % 256 = 0 ∧ a % 256 = 0 then queryWord else plus16)) := by
    intro i inside
    rw [mem]
    exact weights i inside
  let v (col : Fin 2048) := bf (headLane Bool.true (decide (col.val % 256 = 0)))
  have readback (i : TileIndex [rows, 2048]) :
      (queryProjectionResult rest rows 2048 s).mem "vmm_1" (i.1.val * 2048 + i.2.1.val) =
        v i.2.1 :=
    wordsOriginal27 rest rows 2048 initial (preparedOriginal27 rest rows 2048 s)
      rowsFit (Nat.le_refl _) newLeft newRight i
  have flat := flattenWords (rows := rows) (width := 2048) "vmm_1"
    (queryProjectionResult rest rows 2048 s) (by decide) v readback
  intro off inside
  have observed := flat off inside
  dsimp only [v] at observed
  rw [show off % 2048 % 256 = off % 256 by omega] at observed
  exact observed

#axiomsClean queryProjection_words

theorem executeWordsOriginal27 (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputs : MemoryAs s "vto_copy_17" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "vto_copy_2" 524288
      (fun a => bf (if a / 256 % 256 = 0 ∧ a % 256 = 0 then queryWord else plus16)))
    (leftFit : 65536 ≤ b "vto_copy_17") (rightFit : 524288 ≤ b "vto_copy_2")
    (resultFit : 524288 ≤ b "vmm_1") :
    ∃ t, Trace (projectionModel rest) b original27.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "vmm_1" ∨ 524288 ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "vmm_1" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))) :=
  ⟨queryProjectionResult rest 256 2048 s,
    by simpa only [widthOriginal27_exact] using
      queryProjection_trace rest 256 2048 b s (Nat.le_refl _) (Nat.le_refl _) leftFit rightFit resultFit,
    queryProjection_frame rest 256 2048 s (Nat.le_refl _) (Nat.le_refl _),
    queryProjection_words rest 256 s (Nat.le_refl _) inputs weights⟩

#axiomsClean executeWordsOriginal27
end
end VeriTile.Triton.FP.HD256NonAbsorbScore
