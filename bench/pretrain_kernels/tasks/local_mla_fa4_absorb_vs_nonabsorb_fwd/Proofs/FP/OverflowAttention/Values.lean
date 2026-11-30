import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MatrixCandidate63
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MatrixCandidate74
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def outputAddressCandidate63 {rows cols : Nat} (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g*16384+ i.1.val*128+i.2.1.val

theorem outputInjectiveCandidate63 (rows cols : Nat) (g : Nat) (fit : cols≤128) :
    Function.Injective (@outputAddressCandidate63 rows cols g) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddressCandidate63 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputWordsCandidate63 (rest : Algebra Word)  (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate63 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤128)
    (left : FirstHeadRows s "candidate_vto_copy_22" 8 (fun j=>bf (overflowWeight j))) (right : MemoryAs s "candidate_vbmm_1" 262144 (fun _=>bf plus16))
     (i : TileIndex [rows,cols]) (groupFit : g<8) (queryZero : i.1.val=0) :
    (workCandidate63 rest  rows cols s g axes).val.mem "candidate_vbmm_3" (outputAddressCandidate63 g i)=bf nan16 := by
  simp only [workCandidate63]
  erw [State.scatter_readback "candidate_vbmm_3" (outputAddressCandidate63 g) _ _ i (outputInjectiveCandidate63 rows cols g colsFit)]
  try dsimp only

  have a (l : Fin 128) :
      (s.mem "candidate_vto_copy_22" ((g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128)).read .bf16=store16 (overflowWeight l) := by
    have lFit := l.isLt
    have loc : (g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128=g*16384+l.val := by rw [queryZero]; omega
    rw [loc,left ⟨g,groupFit⟩ l,read_bf]
  have b (l : Fin 128) :
      (s.mem "candidate_vbmm_1" ((g%8*16384+l.val*128+i.2.1.val)/128%128*1024+(g%8*16384+l.val*128+i.2.1.val)/16384%8*128+(g%8*16384+l.val*128+i.2.1.val)%128)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply nan_result rest
  · intro l
    simpa only using a l
  · intro l
    simpa only using b l

#axiomsClean outputWordsCandidate63
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem outputFrameCandidate63 {rows cols : Nat} (rest : Algebra Word)  (s : State Word) (g : Nat)
    (axes : AxesCandidate63 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠outputAddressCandidate63 g i) :
    (workCandidate63 rest  rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [workCandidate63]
  exact State.scatter_frame "candidate_vbmm_3" (outputAddressCandidate63 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

structure OutputProgressCandidate63 (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : AxesCandidate63 128 128 a
  observed : FirstHeadRows a "candidate_vbmm_3" g (fun _=>bf nan16)
  frame : ∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_3" ∨ 131072≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareCandidate63 workCandidate63 in
theorem runOutputCandidate63 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : FirstHeadRows s "candidate_vto_copy_22" 8 (fun j=>bf (overflowWeight j))) (right : MemoryAs s "candidate_vbmm_1" 262144 (fun a=>bf plus16))
    (readLeft :  131072≤b "candidate_vto_copy_22") (readRight : 262144≤b "candidate_vbmm_1") (write : 131072≤b "candidate_vbmm_3") :
    ∃ t, Trace (model rest) b candidate63.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_3" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      FirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf nan16) := by
  let a := prepareCandidate63 rest 128 128 s
  have firstRun : Trace (model rest) b (startCandidate63 128 128) s a.val :=
    ⟨a.property,safePrepareCandidate63 rest 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate63; rfl
  have ready : OutputProgressCandidate63 s 0 a.val :=
    ⟨preparedCandidate63 rest 128 128 s,(fun idx => Fin.elim0 idx),fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<8) (known : OutputProgressCandidate63 s g p) :
      ∃ t, Trace (model rest) b (bodyCandidate63 128 128) (p.setReg "r63_group" .nat [] (fun _=>g)) t ∧
        OutputProgressCandidate63 s (g+1) t := by
    let t := workCandidate63 rest 128 128 p g known.axes
    have wrote : Trace (model rest) b (bodyCandidate63 128 128) (p.setReg "r63_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkCandidate63 rest 128 128 p g known.axes b (by decide) (by decide) live readLeft readRight write⟩
    have pLeft := heads_preserve known.frame (by decide : ("candidate_vto_copy_22" : RegionName) ≠ "candidate_vbmm_3") left
    have pRight := memory_preserve known.frame (by decide : ("candidate_vbmm_1" : RegionName) ≠ "candidate_vbmm_3") right
    refine ⟨t.val,wrote,stableAxesCandidate63 rest 128 128 p g known.axes,?_,?_⟩
    · intro bank j
      have assigned := bank.isLt
      by_cases earlier : bank.val<g
      · have away (i : TileIndex [128,128]) : bank.val*16384+j.val≠outputAddressCandidate63 g i := by
          have bj := j.isLt
          unfold outputAddressCandidate63
          omega
        exact (outputFrameCandidate63 rest p g known.axes "candidate_vbmm_3" _ (Or.inr away)).trans
          (known.observed ⟨bank.val,earlier⟩ j)
      · let i : TileIndex [128,128] := (0,j,PUnit.unit)
        have loc : outputAddressCandidate63 g i=bank.val*16384+j.val := by
          have h : bank.val=g := by omega
          change g*16384+(0 : Nat)*128+j.val=bank.val*16384+j.val
          simp only [h,Nat.zero_mul,Nat.add_zero]
        rw [←loc]
        exact outputWordsCandidate63 rest 128 128 p g known.axes (by decide) (by decide) pLeft pRight i live rfl
    · intro r off outside
      have away : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [128,128], off≠outputAddressCandidate63 g i := by
        refine outside.imp_right (fun far i => ?_)
        unfold outputAddressCandidate63
        have h1 := i.1.isLt
        have h2 := i.2.1.isLt
        omega
      exact (outputFrameCandidate63 rest p g known.axes r off away).trans (known.frame r off outside)
  obtain ⟨t,remainder,finish⟩ := indexed_loop (model rest) b "r63_group" 8
    (bodyCandidate63 128 128) (OutputProgressCandidate63 s) a.val ready advance
  rw [←widthCandidate63_exact,splitCandidate63]
  exact ⟨t,firstRun.concat remainder,finish.frame,finish.observed⟩

#axiomsClean runOutputCandidate63
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def outputAddressCandidate74 {rows cols : Nat} (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g*16384+ i.1.val*128+i.2.1.val

theorem outputInjectiveCandidate74 (rows cols : Nat) (g : Nat) (fit : cols≤128) :
    Function.Injective (@outputAddressCandidate74 rows cols g) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddressCandidate74 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputWordsCandidate74 (rest : Algebra Word)  (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate74 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤128)
    (left : FirstHeadRows s "candidate_vto_copy_25" 8 (fun j=>bf (overflowWeight j))) (right : MemoryAs s "candidate_vbmm_1" 262144 (fun _=>bf plus16))
     (i : TileIndex [rows,cols]) (groupFit : g<8) (queryZero : i.1.val=0) :
    (workCandidate74 rest  rows cols s g axes).val.mem "candidate_vbmm_5" (outputAddressCandidate74 g i)=bf nan16 := by
  simp only [workCandidate74]
  erw [State.scatter_readback "candidate_vbmm_5" (outputAddressCandidate74 g) _ _ i (outputInjectiveCandidate74 rows cols g colsFit)]
  try dsimp only

  have a (l : Fin 128) :
      (s.mem "candidate_vto_copy_25" ((g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128)).read .bf16=store16 (overflowWeight l) := by
    have lFit := l.isLt
    have loc : (g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128=g*16384+l.val := by rw [queryZero]; omega
    rw [loc,left ⟨g,groupFit⟩ l,read_bf]
  have b (l : Fin 128) :
      (s.mem "candidate_vbmm_1" ((g%8*16384+l.val*128+i.2.1.val)/128%128*1024+(g%8*16384+l.val*128+i.2.1.val)/16384%8*128+(g%8*16384+l.val*128+i.2.1.val)%128+131072)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply nan_result rest
  · intro l
    simpa only using a l
  · intro l
    simpa only using b l

#axiomsClean outputWordsCandidate74
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem outputFrameCandidate74 {rows cols : Nat} (rest : Algebra Word)  (s : State Word) (g : Nat)
    (axes : AxesCandidate74 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_5" ∨ ∀ i : TileIndex [rows,cols], off≠outputAddressCandidate74 g i) :
    (workCandidate74 rest  rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [workCandidate74]
  exact State.scatter_frame "candidate_vbmm_5" (outputAddressCandidate74 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

structure OutputProgressCandidate74 (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : AxesCandidate74 128 128 a
  observed : FirstHeadRows a "candidate_vbmm_5" g (fun _=>bf nan16)
  frame : ∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_5" ∨ 131072≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareCandidate74 workCandidate74 in
theorem runOutputCandidate74 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : FirstHeadRows s "candidate_vto_copy_25" 8 (fun j=>bf (overflowWeight j))) (right : MemoryAs s "candidate_vbmm_1" 262144 (fun a=>bf plus16))
    (readLeft :  131072≤b "candidate_vto_copy_25") (readRight : 262144≤b "candidate_vbmm_1") (write : 131072≤b "candidate_vbmm_5") :
    ∃ t, Trace (model rest) b candidate74.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_5" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      FirstHeadRows t "candidate_vbmm_5" 8 (fun _=>bf nan16) := by
  let a := prepareCandidate74 rest 128 128 s
  have firstRun : Trace (model rest) b (startCandidate74 128 128) s a.val :=
    ⟨a.property,safePrepareCandidate74 rest 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate74; rfl
  have ready : OutputProgressCandidate74 s 0 a.val :=
    ⟨preparedCandidate74 rest 128 128 s,(fun idx => Fin.elim0 idx),fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<8) (known : OutputProgressCandidate74 s g p) :
      ∃ t, Trace (model rest) b (bodyCandidate74 128 128) (p.setReg "r74_group" .nat [] (fun _=>g)) t ∧
        OutputProgressCandidate74 s (g+1) t := by
    let t := workCandidate74 rest 128 128 p g known.axes
    have wrote : Trace (model rest) b (bodyCandidate74 128 128) (p.setReg "r74_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkCandidate74 rest 128 128 p g known.axes b (by decide) (by decide) live readLeft readRight write⟩
    have pLeft := heads_preserve known.frame (by decide : ("candidate_vto_copy_25" : RegionName) ≠ "candidate_vbmm_5") left
    have pRight := memory_preserve known.frame (by decide : ("candidate_vbmm_1" : RegionName) ≠ "candidate_vbmm_5") right
    refine ⟨t.val,wrote,stableAxesCandidate74 rest 128 128 p g known.axes,?_,?_⟩
    · intro bank j
      have assigned := bank.isLt
      by_cases earlier : bank.val<g
      · have away (i : TileIndex [128,128]) : bank.val*16384+j.val≠outputAddressCandidate74 g i := by
          have bj := j.isLt
          unfold outputAddressCandidate74
          omega
        exact (outputFrameCandidate74 rest p g known.axes "candidate_vbmm_5" _ (Or.inr away)).trans
          (known.observed ⟨bank.val,earlier⟩ j)
      · let i : TileIndex [128,128] := (0,j,PUnit.unit)
        have loc : outputAddressCandidate74 g i=bank.val*16384+j.val := by
          have h : bank.val=g := by omega
          change g*16384+(0 : Nat)*128+j.val=bank.val*16384+j.val
          simp only [h,Nat.zero_mul,Nat.add_zero]
        rw [←loc]
        exact outputWordsCandidate74 rest 128 128 p g known.axes (by decide) (by decide) pLeft pRight i live rfl
    · intro r off outside
      have away : r≠"candidate_vbmm_5" ∨ ∀ i : TileIndex [128,128], off≠outputAddressCandidate74 g i := by
        refine outside.imp_right (fun far i => ?_)
        unfold outputAddressCandidate74
        have h1 := i.1.isLt
        have h2 := i.2.1.isLt
        omega
      exact (outputFrameCandidate74 rest p g known.axes r off away).trans (known.frame r off outside)
  obtain ⟨t,remainder,finish⟩ := indexed_loop (model rest) b "r74_group" 8
    (bodyCandidate74 128 128) (OutputProgressCandidate74 s) a.val ready advance
  rw [←widthCandidate74_exact,splitCandidate74]
  exact ⟨t,firstRun.concat remainder,finish.frame,finish.observed⟩

#axiomsClean runOutputCandidate74
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
