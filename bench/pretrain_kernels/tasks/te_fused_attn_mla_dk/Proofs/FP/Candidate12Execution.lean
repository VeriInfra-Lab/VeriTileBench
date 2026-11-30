import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.Candidate12Compute
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def keyCandidate12Matrix (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [192,128]) : Cell Carrier :=
  Cell.mk .real (keyCandidate12StoredWord (selected rest)
    (dot rest .fp32 (keyCandidate12InputA (selected rest) s cur) (keyCandidate12InputB (selected rest) s cur)) i)

theorem keyCandidate12_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur) :
    (keyCandidate12LoadBRun M s cur h).val.regs .real [192,128] "r12_left"=s.regs .real [192,128] "r12_left" := by
  simp [keyCandidate12LoadBRun,State.setReg]

attribute [local irreducible] keyCandidate12Publish keyCandidate12LoadARun keyCandidate12LoadBRun

theorem keyCandidate12_iterates (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" s)
    (reads : ∀ region : RegionName, region ≠ "candidate_vbmm_3" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 196608≤bnd "candidate_vto_copy") (right : 131072≤bnd "candidate_vmul_1")
    (output : 196608≤bnd "candidate_vbmm_3") :
    let M := selected rest
    ∃ t, Trace M bnd keyCandidate12Loop (s.setReg "r12_group" .nat [] (fun _=>cur)) t ∧
      TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" t ∧
      TiledDot.GroupFrame [192,128] "candidate_vbmm_3" cur (cur+1) s t ∧
      ∀ i, t.mem "candidate_vbmm_3" (TiledDot.offset [192,128] cur i)=keyCandidate12Matrix rest start cur i := by
  let M := selected rest
  let active := s.setReg "r12_group" .nat [] (fun _=>cur)
  have h : KeyCandidate12Ready active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := keyCandidate12LoadARun M active cur h
  have ha : KeyCandidate12Ready a.val cur := keyCandidate12LoadA_ready M active cur h
  let b := keyCandidate12LoadBRun M a.val cur ha
  have hb : KeyCandidate12Ready b.val cur := keyCandidate12LoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := keyCandidate12LoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (keyCandidate12LoadB_mem M a.val cur ha).trans aMem
  let xs := keyCandidate12InputA M start cur
  let ys := keyCandidate12InputB M start cur
  have oldX : keyCandidate12InputA M active cur=xs := by
    funext i
    apply congrArg M.fp32Load
    apply congrArg (Cell.read .real)
    exact reads "candidate_vto_copy" (by decide) _
  have oldY : keyCandidate12InputB M a.val cur=ys := by
    funext i
    apply congrArg M.fp32Load
    apply congrArg (Cell.read .real)
    rw [aMem]
    exact reads "candidate_vmul_1" (by decide) _
  have lx : b.val.regs .real [192,128] "r12_left"=some xs := by
    rw [keyCandidate12_keeps_left M a.val cur ha,keyCandidate12LoadA_reg M active cur h,oldX]
  have ly : b.val.regs .real [128,128] "r12_right"=some ys := by
    rw [keyCandidate12LoadB_reg M a.val cur ha,oldY]
  let z := dot rest .fp32 xs ys
  have compute (prec : Option ComputeDType) :
      M.dot prec (batch:=[]) xs ys=some z :=
    dot_real rest prec xs ys
  let f := keyCandidate12Publish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd keyCandidate12LoadA active a.val :=
    ⟨a.property,keyCandidate12LoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd keyCandidate12LoadB a.val b.val :=
    ⟨b.property,keyCandidate12LoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd keyCandidate12Compute b.val f.val :=
    ⟨f.property,keyCandidate12_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,keyCandidate12_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    keyCandidate12_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [keyCandidate12_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (keyCandidate12_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem keyCandidate12_execution (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 196608≤bounds "candidate_vto_copy") (right : 131072≤bounds "candidate_vmul_1") (dest : 196608≤bounds "candidate_vbmm_3") :
    ∃ t, Trace (selected rest) bounds keyCandidate12.surfaceBody s t ∧
      TiledDot.GroupFrame [192,128] "candidate_vbmm_3" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "candidate_vbmm_3" (TiledDot.offset [192,128] g i)=keyCandidate12Matrix rest s g i := by
  let M := selected rest
  let head := keyCandidate12Prepare M s
  have headTrace : Trace M bounds keyCandidate12Head s head.val :=
    ⟨head.property,keyCandidate12_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" t ∧
    ∀ region : RegionName, region ≠ "candidate_vbmm_3" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨keyCandidate12_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M keyCandidate12Loop (z.setReg "r12_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds keyCandidate12Loop (z.setReg "r12_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ TiledDot.GroupFrame [192,128] "candidate_vbmm_3" cur (cur+1) z u ∧
        ∀ i, u.mem "candidate_vbmm_3" (TiledDot.offset [192,128] cur i)=keyCandidate12Matrix rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      keyCandidate12_iterates rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := TiledDot.group_range [192,128] M bounds "r12_group" keyCandidate12Loop 8
    "candidate_vbmm_3" (keyCandidate12Matrix rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [keyCandidate12_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean keyCandidate12_execution
end
end VeriTile.Triton.FP.TEMlaPair.Forward
