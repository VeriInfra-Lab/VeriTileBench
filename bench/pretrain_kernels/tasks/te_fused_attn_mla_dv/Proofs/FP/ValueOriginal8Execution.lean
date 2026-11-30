import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.ValueOriginal8Compute
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def valueOriginal8Matrix (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (valueOriginal8StoredWord (selected rest)
    (dot rest .bf16 (valueOriginal8InputA s cur) (valueOriginal8InputB s cur)) i)

theorem valueOriginal8_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : ValueOriginal8Ready s cur) :
    (valueOriginal8LoadBRun M s cur h).val.regs .bf16 [128,128] "r8_left"=s.regs .bf16 [128,128] "r8_left" := by
  simp [valueOriginal8LoadBRun,State.setReg]

attribute [local irreducible] valueOriginal8Publish valueOriginal8LoadARun valueOriginal8LoadBRun

theorem valueOriginal8_iterates (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "vto_copy_1") (right : 131072≤bnd "input2")
    (output : 131072≤bnd "vbmm_2") :
    let M := selected rest
    ∃ t, Trace M bnd valueOriginal8Loop (s.setReg "r8_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
      GroupFrame "vbmm_2" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_2" (dotOffset cur i)=valueOriginal8Matrix rest start cur i := by
  let M := selected rest
  let active := s.setReg "r8_group" .nat [] (fun _=>cur)
  have h : ValueOriginal8Ready active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := valueOriginal8LoadARun M active cur h
  have ha : ValueOriginal8Ready a.val cur := valueOriginal8LoadA_ready M active cur h
  let b := valueOriginal8LoadBRun M a.val cur ha
  have hb : ValueOriginal8Ready b.val cur := valueOriginal8LoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := valueOriginal8LoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (valueOriginal8LoadB_mem M a.val cur ha).trans aMem
  let xs := valueOriginal8InputA start cur
  let ys := valueOriginal8InputB start cur
  have oldX : valueOriginal8InputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "vto_copy_1" (by decide) _
  have oldY : valueOriginal8InputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r8_left"=some xs := by
    rw [valueOriginal8_keeps_left M a.val cur ha,valueOriginal8LoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r8_right"=some ys := by
    rw [valueOriginal8LoadB_reg M a.val cur ha,oldY]
  let z := dot rest .bf16 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_bf16 rest prec xs ys
  let f := valueOriginal8Publish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd valueOriginal8LoadA active a.val :=
    ⟨a.property,valueOriginal8LoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd valueOriginal8LoadB a.val b.val :=
    ⟨b.property,valueOriginal8LoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd valueOriginal8Compute b.val f.val :=
    ⟨f.property,valueOriginal8_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,valueOriginal8_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    valueOriginal8_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [valueOriginal8_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (valueOriginal8_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem valueOriginal8_execution (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "vto_copy_1") (right : 131072≤bounds "input2") (dest : 131072≤bounds "vbmm_2") :
    ∃ t, Trace (selected rest) bounds Value.original8.surfaceBody s t ∧
      GroupFrame "vbmm_2" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm_2" (dotOffset g i)=valueOriginal8Matrix rest s g i := by
  let M := selected rest
  let head := valueOriginal8Prepare M s
  have headTrace : Trace M bounds valueOriginal8Head s head.val :=
    ⟨head.property,valueOriginal8_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨valueOriginal8_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M valueOriginal8Loop (z.setReg "r8_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds valueOriginal8Loop (z.setReg "r8_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm_2" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_2" (dotOffset cur i)=valueOriginal8Matrix rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      valueOriginal8_iterates rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r8_group" valueOriginal8Loop 8
    "vbmm_2" (valueOriginal8Matrix rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [valueOriginal8_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean valueOriginal8_execution
end
end VeriTile.Triton.FP.TEMlaPair.Forward
