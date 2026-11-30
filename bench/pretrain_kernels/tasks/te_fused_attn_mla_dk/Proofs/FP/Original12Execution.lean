import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.Original12Compute
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def keyOriginal12Matrix (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [192,128]) : Cell Carrier :=
  Cell.mk .bf16 (keyOriginal12StoredWord (selected rest)
    (dot rest .bf16 (keyOriginal12InputA s cur) (keyOriginal12InputB s cur)) i)

theorem keyOriginal12_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur) :
    (keyOriginal12LoadBRun M s cur h).val.regs .bf16 [192,128] "r12_left"=s.regs .bf16 [192,128] "r12_left" := by
  simp [keyOriginal12LoadBRun,State.setReg]

attribute [local irreducible] keyOriginal12Publish keyOriginal12LoadARun keyOriginal12LoadBRun

theorem keyOriginal12_iterates (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 196608≤bnd "input0") (right : 131072≤bnd "vmul_1")
    (output : 196608≤bnd "vbmm_3") :
    let M := selected rest
    ∃ t, Trace M bnd keyOriginal12Loop (s.setReg "r12_group" .nat [] (fun _=>cur)) t ∧
      TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" t ∧
      TiledDot.GroupFrame [192,128] "vbmm_3" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_3" (TiledDot.offset [192,128] cur i)=keyOriginal12Matrix rest start cur i := by
  let M := selected rest
  let active := s.setReg "r12_group" .nat [] (fun _=>cur)
  have h : KeyOriginal12Ready active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := keyOriginal12LoadARun M active cur h
  have ha : KeyOriginal12Ready a.val cur := keyOriginal12LoadA_ready M active cur h
  let b := keyOriginal12LoadBRun M a.val cur ha
  have hb : KeyOriginal12Ready b.val cur := keyOriginal12LoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := keyOriginal12LoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (keyOriginal12LoadB_mem M a.val cur ha).trans aMem
  let xs := keyOriginal12InputA start cur
  let ys := keyOriginal12InputB start cur
  have oldX : keyOriginal12InputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : keyOriginal12InputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "vmul_1" (by decide) _
  have lx : b.val.regs .bf16 [192,128] "r12_left"=some xs := by
    rw [keyOriginal12_keeps_left M a.val cur ha,keyOriginal12LoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r12_right"=some ys := by
    rw [keyOriginal12LoadB_reg M a.val cur ha,oldY]
  let z := dot rest .bf16 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_bf16 rest prec xs ys
  let f := keyOriginal12Publish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd keyOriginal12LoadA active a.val :=
    ⟨a.property,keyOriginal12LoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd keyOriginal12LoadB a.val b.val :=
    ⟨b.property,keyOriginal12LoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd keyOriginal12Compute b.val f.val :=
    ⟨f.property,keyOriginal12_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,keyOriginal12_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    keyOriginal12_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [keyOriginal12_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (keyOriginal12_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem keyOriginal12_execution (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 196608≤bounds "input0") (right : 131072≤bounds "vmul_1") (dest : 196608≤bounds "vbmm_3") :
    ∃ t, Trace (selected rest) bounds keyOriginal12.surfaceBody s t ∧
      TiledDot.GroupFrame [192,128] "vbmm_3" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm_3" (TiledDot.offset [192,128] g i)=keyOriginal12Matrix rest s g i := by
  let M := selected rest
  let head := keyOriginal12Prepare M s
  have headTrace : Trace M bounds keyOriginal12Head s head.val :=
    ⟨head.property,keyOriginal12_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨keyOriginal12_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M keyOriginal12Loop (z.setReg "r12_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds keyOriginal12Loop (z.setReg "r12_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ TiledDot.GroupFrame [192,128] "vbmm_3" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_3" (TiledDot.offset [192,128] cur i)=keyOriginal12Matrix rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      keyOriginal12_iterates rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := TiledDot.group_range [192,128] M bounds "r12_group" keyOriginal12Loop 8
    "vbmm_3" (keyOriginal12Matrix rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [keyOriginal12_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean keyOriginal12_execution
end
end VeriTile.Triton.FP.TEMlaPair.Forward
