import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Original37MatrixWords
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

theorem matrixFrameOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal37 rows cols s) (colsFit : cols≤3584) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"vmm_3" ∨ 917504≤off) :
    (workOriginal37 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workOriginal37]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm_3"
    (fun j=> j.1.val*3584+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*3584+j.2.1.val
      omega)) _

private theorem prepareOriginal37_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepareOriginal37 rest rows cols s).val.mem = s.mem := rfl

#axiomsClean matrixFrameOriginal37
#axiomsClean prepareOriginal37_mem

private def keyProjectionResult (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  (workOriginal37 rest rows cols (prepareOriginal37 rest rows cols s).val
    (preparedOriginal37 rest rows cols s)).val

attribute [local irreducible] prepareOriginal37 workOriginal37 in
private theorem keyProjection_trace (rest : Algebra Word) (rows cols : Nat)
    (b : RegionName → Nat) (s : State Word) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 3584)
    (leftFit : 65536 ≤ b "vto_copy_19") (rightFit : 917504 ≤ b "vto_copy_5")
    (resultFit : 917504 ≤ b "vmm_3") :
    Trace (projectionModel rest) b (widthOriginal37 rows cols).surfaceBody s
      (keyProjectionResult rest rows cols s) := by
  let initial := prepareOriginal37 rest rows cols s
  let ready := preparedOriginal37 rest rows cols s
  let work := workOriginal37 rest rows cols initial.val ready
  have first : Trace (projectionModel rest) b (startOriginal37 rows cols) s initial.val :=
    ⟨initial.property, safePrepareOriginal37 rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyOriginal37 rows cols) initial.val work.val :=
    ⟨work.property, safeWorkOriginal37 rest rows cols initial.val ready b
      rowsFit colsFit leftFit rightFit resultFit⟩
  rw [splitOriginal37]
  exact first.concat last

#axiomsClean keyProjection_trace

attribute [local irreducible] prepareOriginal37 workOriginal37 in
private theorem keyProjection_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 3584) (r : RegionName) (off : Nat)
    (outside : r ≠ "vmm_3" ∨ 917504 ≤ off) :
    (keyProjectionResult rest rows cols s).mem r off = s.mem r off := by
  let initial : State Word := (prepareOriginal37 rest rows cols s).val
  let axes : AxesOriginal37 rows cols initial := preparedOriginal37 rest rows cols s
  let final : State Word := (workOriginal37 rest rows cols initial axes).val
  change final.mem r off = s.mem r off
  have kept : final.mem r off = initial.mem r off :=
    matrixFrameOriginal37 rest rows cols initial axes colsFit rowsFit r off outside
  have before : initial.mem r off = s.mem r off :=
    congrArg (fun mem : RegionName → Nat → Cell Word => mem r off)
      (prepareOriginal37_mem rest rows cols s)
  exact kept.trans before

#axiomsClean keyProjection_frame

attribute [local irreducible] prepareOriginal37 workOriginal37 in
private theorem keyProjection_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "vto_copy_19" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16))) :
    MemoryAs (keyProjectionResult rest rows 3584 s) "vmm_3" (rows * 3584)
      (fun a => bf (headLane Bool.false (decide (a % 448 = 0)))) := by
  let initial : State Word := (prepareOriginal37 rest rows 3584 s).val
  have mem : initial.mem = s.mem := prepareOriginal37_mem rest rows 3584 s
  have newLeft : MemoryAs initial "vto_copy_19" 65536 (fun _ => bf one16) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  have newRight : MemoryAs initial "vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)) := by
    intro i inside
    rw [mem]
    exact weights i inside
  let v (col : Fin 3584) := bf (headLane Bool.false (decide (col.val % 448 = 0)))
  have readback (i : TileIndex [rows, 3584]) :
      (keyProjectionResult rest rows 3584 s).mem "vmm_3" (i.1.val * 3584 + i.2.1.val) =
        v i.2.1 :=
    wordsOriginal37 rest rows 3584 initial (preparedOriginal37 rest rows 3584 s)
      rowsFit (Nat.le_refl _) newLeft newRight i
  have flat := flattenWords (rows := rows) (width := 3584) "vmm_3"
    (keyProjectionResult rest rows 3584 s) (by decide) v readback
  intro off inside
  have observed := flat off inside
  dsimp only [v] at observed
  rw [show off % 3584 % 448 = off % 448 by omega] at observed
  exact observed

#axiomsClean keyProjection_words

theorem executeWordsOriginal37 (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputs : MemoryAs s "vto_copy_19" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)))
    (leftFit : 65536 ≤ b "vto_copy_19") (rightFit : 917504 ≤ b "vto_copy_5")
    (resultFit : 917504 ≤ b "vmm_3") :
    ∃ t, Trace (projectionModel rest) b original37.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "vmm_3" ∨ 917504 ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "vmm_3" 917504 (fun a => bf (headLane Bool.false (decide (a % 448 = 0)))) :=
  ⟨keyProjectionResult rest 256 3584 s,
    by simpa only [widthOriginal37_exact] using
      keyProjection_trace rest 256 3584 b s (Nat.le_refl _) (Nat.le_refl _) leftFit rightFit resultFit,
    keyProjection_frame rest 256 3584 s (Nat.le_refl _) (Nat.le_refl _),
    keyProjection_words rest 256 s (Nat.le_refl _) inputs weights⟩

#axiomsClean executeWordsOriginal37
end
end VeriTile.Triton.FP.HD256NonAbsorbScore
