import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate25MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original27MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 19000000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem queryWordsCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
     (axes : AxesCandidate25 rows cols s) (rowsFit : rows≤256) (colsFit : cols≤1536)
    (inputs : MemoryAs s "candidate_vto_copy_17" 65536 (fun _=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_2" 393216
      (fun a=>bf (if a/256%192=0 ∧ a%256=0 then one16 else plus16))) (i : TileIndex [rows,cols]) :
    (workCandidate25 rest rows cols s  axes).val.mem "candidate_vmm_1" ( i.1.val*1536+i.2.1.val)=
      bf (queryHead (decide (i.2.1.val%192=0))) := by
  simp only [workCandidate25]
  erw [State.scatter_readback (shape:=[rows,cols]) "candidate_vmm_1" (fun j=> j.1.val*1536+j.2.1.val)
    _ _ i (injCandidate25 rows cols  colsFit)]
  try dsimp only
  have lhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_17" ((i.1.val*256+l.val)/32768%2*32768+(i.1.val*256+l.val)/256%128*256+l.val%256)).read .bf16=store16 one16 := by
    have r := i.1.isLt
    have lane := l.isLt
    rw [inputs _ (by omega),read_bf]
  have rhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_2" (i.2.1.val%1536*256+l.val%256)).read .bf16 =
        store16 (queryHead (decide (i.2.1.val%192=0 ∧ l.val=0))) := by
    have c := i.2.1.isLt
    have lane := l.isLt
    rw [weights _ (by omega),read_bf]
    have selection : ((i.2.1.val%1536*256+l.val%256)/256%192=0 ∧ (i.2.1.val%1536*256+l.val%256)%256=0) ↔
      i.2.1.val%192=0 ∧ l.val=0 := by
      omega
    by_cases h : i.2.1.val%192=0 ∧ l.val=0
    · have selected := selection.mpr h
      rw [if_pos selected,show decide (i.2.1.val%192=0 ∧ l.val=0)=Bool.true from decide_eq_true h]
      rfl
    · have unselected : ¬ ((i.2.1.val%1536*256+l.val%256)/256%192=0 ∧ (i.2.1.val%1536*256+l.val%256)%256=0) :=
        fun selected => h (selection.mp selected)
      rw [if_neg unselected,show decide (i.2.1.val%192=0 ∧ l.val=0)=Bool.false from decide_eq_false h]
      rfl
  apply query_projection rest (show 0 < 256 by decide) _ _ _
  · intro l
    simpa only using lhs l
  · simpa using rhs (0 : Fin 256)
  · intro l nonzero
    simpa only [nonzero,and_false, decide_false, queryHead, Bool.false_eq_true, if_false] using rhs l

attribute [local irreducible] prepareCandidate25 workCandidate25 in
theorem executeQueryCandidate25 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (rows : Nat) (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "candidate_vto_copy_17" 65536 (fun a=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then one16 else plus16)))
    (leftFit : 65536≤b "candidate_vto_copy_17") (rightFit : 393216≤b "candidate_vto_copy_2")
    (resultFit : 393216≤b "candidate_vmm_1") :
    ∃ t, Trace (model rest) b (widthCandidate25 rows 1536).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_1" ∨ 393216≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vmm_1" (rows * 1536) (fun a=>bf (queryHead (decide (a%192=0)))) := by
  let a := prepareCandidate25 rest rows 1536 s
  let valid := preparedCandidate25 rest rows 1536 s
  let t := workCandidate25 rest rows 1536 a.val  valid
  have first : Trace (model rest) b (startCandidate25 rows 1536) s a.val :=
    ⟨a.property,safePrepareCandidate25 rest rows 1536 s b⟩
  have middle : Trace (model rest) b (bodyCandidate25 rows 1536) a.val t.val :=
    ⟨t.property,safeWorkCandidate25 rest rows 1536 a.val  valid b
      rowsFit (Nat.le_refl _)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate25; rfl
  have newLeft : MemoryAs a.val "candidate_vto_copy_17" 65536 (fun a=>bf one16) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "candidate_vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then one16 else plus16)) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [splitCandidate25]
    exact first.concat (middle)
  · intro r off other
    exact (matrixFrameCandidate25 rest rows 1536 a.val valid (Nat.le_refl _) rowsFit r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 1536) := bf (queryHead (decide (col.val%192=0)))
    have readback (i : TileIndex [rows,1536]) := queryWordsCandidate25 rest rows 1536 a.val  valid
          rowsFit (Nat.le_refl _) newLeft newRight i
    have flat := flattenWords (rows := rows) "candidate_vmm_1" t.val (by decide : 0<1536) v (by
      intro i
      simpa only [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed
    rw [show off%1536%192=off%192 by omega] at observed
    exact observed

#axiomsClean queryWordsCandidate25
#axiomsClean executeQueryCandidate25

private theorem queryWordsOriginal27 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
     (axes : AxesOriginal27 rows cols s) (rowsFit : rows≤256) (colsFit : cols≤1536)
    (inputs : MemoryAs s "vto_copy_17" 65536 (fun _=>bf one16))
    (weights : MemoryAs s "vto_copy_2" 393216
      (fun a=>bf (if a/256%192=0 ∧ a%256=0 then one16 else plus16))) (i : TileIndex [rows,cols]) :
    (workOriginal27 rest rows cols s  axes).val.mem "vmm_1" ( i.1.val*1536+i.2.1.val)=
      bf (queryHead (decide (i.2.1.val%192=0))) := by
  simp only [workOriginal27]
  erw [State.scatter_readback (shape:=[rows,cols]) "vmm_1" (fun j=> j.1.val*1536+j.2.1.val)
    _ _ i (injOriginal27 rows cols  colsFit)]
  try dsimp only
  have lhs (l : Fin 256) :
      (s.mem "vto_copy_17" ((i.1.val*256+l.val)/32768%2*32768+(i.1.val*256+l.val)/256%128*256+l.val%256)).read .bf16=store16 one16 := by
    have r := i.1.isLt
    have lane := l.isLt
    rw [inputs _ (by omega),read_bf]
  have rhs (l : Fin 256) :
      (s.mem "vto_copy_2" (i.2.1.val%1536*256+l.val%256)).read .bf16 =
        store16 (queryHead (decide (i.2.1.val%192=0 ∧ l.val=0))) := by
    have c := i.2.1.isLt
    have lane := l.isLt
    rw [weights _ (by omega),read_bf]
    have selection : ((i.2.1.val%1536*256+l.val%256)/256%192=0 ∧ (i.2.1.val%1536*256+l.val%256)%256=0) ↔
      i.2.1.val%192=0 ∧ l.val=0 := by
      omega
    by_cases h : i.2.1.val%192=0 ∧ l.val=0
    · have selected := selection.mpr h
      rw [if_pos selected,show decide (i.2.1.val%192=0 ∧ l.val=0)=Bool.true from decide_eq_true h]
      rfl
    · have unselected : ¬ ((i.2.1.val%1536*256+l.val%256)/256%192=0 ∧ (i.2.1.val%1536*256+l.val%256)%256=0) :=
        fun selected => h (selection.mp selected)
      rw [if_neg unselected,show decide (i.2.1.val%192=0 ∧ l.val=0)=Bool.false from decide_eq_false h]
      rfl
  apply query_projection rest (show 0 < 256 by decide) _ _ _
  · intro l
    simpa only using lhs l
  · simpa using rhs (0 : Fin 256)
  · intro l nonzero
    simpa only [nonzero,and_false, decide_false, queryHead, Bool.false_eq_true, if_false] using rhs l

attribute [local irreducible] prepareOriginal27 workOriginal27 in
theorem executeQueryOriginal27 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (rows : Nat) (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "vto_copy_17" 65536 (fun a=>bf one16))
    (weights : MemoryAs s "vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then one16 else plus16)))
    (leftFit : 65536≤b "vto_copy_17") (rightFit : 393216≤b "vto_copy_2")
    (resultFit : 393216≤b "vmm_1") :
    ∃ t, Trace (model rest) b (widthOriginal27 rows 1536).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vmm_1" ∨ 393216≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vmm_1" (rows * 1536) (fun a=>bf (queryHead (decide (a%192=0)))) := by
  let a := prepareOriginal27 rest rows 1536 s
  let valid := preparedOriginal27 rest rows 1536 s
  let t := workOriginal27 rest rows 1536 a.val  valid
  have first : Trace (model rest) b (startOriginal27 rows 1536) s a.val :=
    ⟨a.property,safePrepareOriginal27 rest rows 1536 s b⟩
  have middle : Trace (model rest) b (bodyOriginal27 rows 1536) a.val t.val :=
    ⟨t.property,safeWorkOriginal27 rest rows 1536 a.val  valid b
      rowsFit (Nat.le_refl _)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareOriginal27; rfl
  have newLeft : MemoryAs a.val "vto_copy_17" 65536 (fun a=>bf one16) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then one16 else plus16)) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [splitOriginal27]
    exact first.concat (middle)
  · intro r off other
    exact (matrixFrameOriginal27 rest rows 1536 a.val valid (Nat.le_refl _) rowsFit r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 1536) := bf (queryHead (decide (col.val%192=0)))
    have readback (i : TileIndex [rows,1536]) := queryWordsOriginal27 rest rows 1536 a.val  valid
          rowsFit (Nat.le_refl _) newLeft newRight i
    have flat := flattenWords (rows := rows) "vmm_1" t.val (by decide : 0<1536) v (by
      intro i
      simpa only [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed
    rw [show off%1536%192=off%192 by omega] at observed
    exact observed

#axiomsClean queryWordsOriginal27
#axiomsClean executeQueryOriginal27

private def queryRegisters : RegName ≃ RegName :=
  (Equiv.swap "r27_row" "r25_row").trans <|
  (Equiv.swap "r27_col" "r25_col").trans <|
  (Equiv.swap "r27_lane" "r25_lane").trans <|
  (Equiv.swap "r27_left" "r25_left").trans <|
  (Equiv.swap "r27_right" "r25_right").trans <|
  Equiv.swap "r27_value" "r25_value"

theorem original_query_source :
    ProgramCorrespondence (Renaming.registerOnly queryRegisters)
      original27.surfaceBody ((Kernels.original.surfaceBody.drop 129).take 8) := by
  prove_register_correspondence

theorem candidate_query_source :
    candidate25.surfaceBody = (Kernels.candidate.surfaceBody.drop 129).take 8 := rfl

#axiomsClean original_query_source
#axiomsClean candidate_query_source

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness
