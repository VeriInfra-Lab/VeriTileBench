import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientOriginal7Compute
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def gradientOriginal7Matrix (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (gradientOriginal7StoredWord (selected rest)
    (dot rest .bf16 (gradientOriginal7InputA s cur) (gradientOriginal7InputB s cur)) i)

theorem gradientOriginal7_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur) :
    (gradientOriginal7LoadBRun M s cur h).val.regs .bf16 [128,128] "r7_left"=s.regs .bf16 [128,128] "r7_left" := by
  simp [gradientOriginal7LoadBRun,State.setReg]

attribute [local irreducible] gradientOriginal7Publish gradientOriginal7LoadARun gradientOriginal7LoadBRun

theorem gradientOriginal7_iterates (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : TiledDot.Axes 128 128 128 "r7_row" "r7_col" "r7_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "input3") (right : 131072≤bnd "input2")
    (output : 131072≤bnd "vbmm_2") :
    let M := selected rest
    ∃ t, Trace M bnd gradientOriginal7Loop (s.setReg "r7_group" .nat [] (fun _=>cur)) t ∧
      TiledDot.Axes 128 128 128 "r7_row" "r7_col" "r7_lane" t ∧
      TiledDot.GroupFrame [128,128] "vbmm_2" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_2" (TiledDot.offset [128,128] cur i)=gradientOriginal7Matrix rest start cur i := by
  let M := selected rest
  let active := s.setReg "r7_group" .nat [] (fun _=>cur)
  have h : GradientOriginal7Ready active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := gradientOriginal7LoadARun M active cur h
  have ha : GradientOriginal7Ready a.val cur := gradientOriginal7LoadA_ready M active cur h
  let b := gradientOriginal7LoadBRun M a.val cur ha
  have hb : GradientOriginal7Ready b.val cur := gradientOriginal7LoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := gradientOriginal7LoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (gradientOriginal7LoadB_mem M a.val cur ha).trans aMem
  let xs := gradientOriginal7InputA start cur
  let ys := gradientOriginal7InputB start cur
  have oldX : gradientOriginal7InputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input3" (by decide) _
  have oldY : gradientOriginal7InputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r7_left"=some xs := by
    rw [gradientOriginal7_keeps_left M a.val cur ha,gradientOriginal7LoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r7_right"=some ys := by
    rw [gradientOriginal7LoadB_reg M a.val cur ha,oldY]
  let z := dot rest .bf16 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_bf16 rest prec xs ys
  let f := gradientOriginal7Publish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd gradientOriginal7LoadA active a.val :=
    ⟨a.property,gradientOriginal7LoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd gradientOriginal7LoadB a.val b.val :=
    ⟨b.property,gradientOriginal7LoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd gradientOriginal7Compute b.val f.val :=
    ⟨f.property,gradientOriginal7_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,gradientOriginal7_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    gradientOriginal7_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [gradientOriginal7_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (gradientOriginal7_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem gradientOriginal7_execution (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "input3") (right : 131072≤bounds "input2") (dest : 131072≤bounds "vbmm_2") :
    ∃ t, Trace (selected rest) bounds gradientOriginal7.surfaceBody s t ∧
      TiledDot.GroupFrame [128,128] "vbmm_2" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm_2" (TiledDot.offset [128,128] g i)=gradientOriginal7Matrix rest s g i := by
  let M := selected rest
  let head := gradientOriginal7Prepare M s
  have headTrace : Trace M bounds gradientOriginal7Head s head.val :=
    ⟨head.property,gradientOriginal7_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    TiledDot.Axes 128 128 128 "r7_row" "r7_col" "r7_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨gradientOriginal7_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M gradientOriginal7Loop (z.setReg "r7_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds gradientOriginal7Loop (z.setReg "r7_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ TiledDot.GroupFrame [128,128] "vbmm_2" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_2" (TiledDot.offset [128,128] cur i)=gradientOriginal7Matrix rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      gradientOriginal7_iterates rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := TiledDot.group_range [128,128] M bounds "r7_group" gradientOriginal7Loop 8
    "vbmm_2" (gradientOriginal7Matrix rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [gradientOriginal7_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean gradientOriginal7_execution
end
end VeriTile.Triton.FP.TEMlaPair.Forward
