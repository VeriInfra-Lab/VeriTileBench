import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Original8Compute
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

def original8Matrix (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (original8StoredWord (selected rest)
    (dot rest .bf16 (original8InputA s cur) (original8InputB s cur)) i)

theorem original8_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : Original8Ready s cur) :
    (original8LoadBRun M s cur h).val.regs .bf16 [128,128] "r8_left"=s.regs .bf16 [128,128] "r8_left" := by
  simp [original8LoadBRun,State.setReg]

attribute [local irreducible] original8Publish original8LoadARun original8LoadBRun

theorem original8_iterates (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_1" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "vto_copy_1") (right : 131072≤bnd "input2")
    (output : 131072≤bnd "vbmm_1") :
    let M := selected rest
    ∃ t, Trace M bnd original8Loop (s.setReg "r8_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
      GroupFrame "vbmm_1" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_1" (dotOffset cur i)=original8Matrix rest start cur i := by
  let M := selected rest
  let active := s.setReg "r8_group" .nat [] (fun _=>cur)
  have h : Original8Ready active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := original8LoadARun M active cur h
  have ha : Original8Ready a.val cur := original8LoadA_ready M active cur h
  let b := original8LoadBRun M a.val cur ha
  have hb : Original8Ready b.val cur := original8LoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := original8LoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (original8LoadB_mem M a.val cur ha).trans aMem
  let xs := original8InputA start cur
  let ys := original8InputB start cur
  have oldX : original8InputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "vto_copy_1" (by decide) _
  have oldY : original8InputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r8_left"=some xs := by
    rw [original8_keeps_left M a.val cur ha,original8LoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r8_right"=some ys := by
    rw [original8LoadB_reg M a.val cur ha,oldY]
  let z := dot rest .bf16 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_bf16 rest prec xs ys
  let f := original8Publish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd original8LoadA active a.val :=
    ⟨a.property,original8LoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd original8LoadB a.val b.val :=
    ⟨b.property,original8LoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd original8Compute b.val f.val :=
    ⟨f.property,original8_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,original8_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    original8_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [original8_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (original8_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem original8_execution (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "vto_copy_1") (right : 131072≤bounds "input2") (dest : 131072≤bounds "vbmm_1") :
    ∃ t, Trace (selected rest) bounds original8.surfaceBody s t ∧
      GroupFrame "vbmm_1" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm_1" (dotOffset g i)=original8Matrix rest s g i := by
  let M := selected rest
  let head := original8Prepare M s
  have headTrace : Trace M bounds original8Head s head.val :=
    ⟨head.property,original8_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_1" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨original8_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M original8Loop (z.setReg "r8_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds original8Loop (z.setReg "r8_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm_1" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_1" (dotOffset cur i)=original8Matrix rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      original8_iterates rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r8_group" original8Loop 8
    "vbmm_1" (original8Matrix rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [original8_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean original8_execution
end
end VeriTile.Triton.FP.TEMlaPair.Forward
