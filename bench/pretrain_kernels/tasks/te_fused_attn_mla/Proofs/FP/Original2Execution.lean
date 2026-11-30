import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Original2Compute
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

def original2Matrix (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (original2StoredWord (selected rest)
    (dot rest .bf16 (original2InputA s cur) (original2InputB s cur)) i)

theorem original2_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : Original2Ready s cur) :
    (original2LoadBRun M s cur h).val.regs .bf16 [128,192] "r2_left"=s.regs .bf16 [128,192] "r2_left" := by
  simp [original2LoadBRun,State.setReg]

attribute [local irreducible] original2Publish original2LoadARun original2LoadBRun

theorem original2_iterates (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 192 "r2_row" "r2_col" "r2_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 196608≤bnd "input0") (right : 196608≤bnd "input1")
    (output : 131072≤bnd "vbmm") :
    let M := selected rest
    ∃ t, Trace M bnd original2Loop (s.setReg "r2_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 192 "r2_row" "r2_col" "r2_lane" t ∧
      GroupFrame "vbmm" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm" (dotOffset cur i)=original2Matrix rest start cur i := by
  let M := selected rest
  let active := s.setReg "r2_group" .nat [] (fun _=>cur)
  have h : Original2Ready active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := original2LoadARun M active cur h
  have ha : Original2Ready a.val cur := original2LoadA_ready M active cur h
  let b := original2LoadBRun M a.val cur ha
  have hb : Original2Ready b.val cur := original2LoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := original2LoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (original2LoadB_mem M a.val cur ha).trans aMem
  let xs := original2InputA start cur
  let ys := original2InputB start cur
  have oldX : original2InputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : original2InputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input1" (by decide) _
  have lx : b.val.regs .bf16 [128,192] "r2_left"=some xs := by
    rw [original2_keeps_left M a.val cur ha,original2LoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [192,128] "r2_right"=some ys := by
    rw [original2LoadB_reg M a.val cur ha,oldY]
  let z := dot rest .bf16 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_bf16 rest prec xs ys
  let f := original2Publish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd original2LoadA active a.val :=
    ⟨a.property,original2LoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd original2LoadB a.val b.val :=
    ⟨b.property,original2LoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd original2Compute b.val f.val :=
    ⟨f.property,original2_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,original2_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    original2_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [original2_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (original2_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem original2_execution (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 196608≤bounds "input0") (right : 196608≤bounds "input1") (dest : 131072≤bounds "vbmm") :
    ∃ t, Trace (selected rest) bounds original2.surfaceBody s t ∧
      GroupFrame "vbmm" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm" (dotOffset g i)=original2Matrix rest s g i := by
  let M := selected rest
  let head := original2Prepare M s
  have headTrace : Trace M bounds original2Head s head.val :=
    ⟨head.property,original2_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 192 "r2_row" "r2_col" "r2_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨original2_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M original2Loop (z.setReg "r2_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds original2Loop (z.setReg "r2_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm" (dotOffset cur i)=original2Matrix rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      original2_iterates rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r2_group" original2Loop 8
    "vbmm" (original2Matrix rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [original2_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean original2_execution
end
end VeriTile.Triton.FP.TEMlaPair.Forward
