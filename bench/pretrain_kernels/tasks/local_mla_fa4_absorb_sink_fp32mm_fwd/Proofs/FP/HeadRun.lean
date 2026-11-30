import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.HeadCode
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.HeadRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open HeadCode
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 23000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private def address {m n : Nat} (g : Nat) (i : TileIndex [m,n]) :=
  g * 32768 + i.1.val * 128 + i.2.1.val

private theorem injective_address (m n g : Nat) (columns : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def LeftRows (s : State Word) : Prop :=
  ∀ g : Fin 8, ∀ i : Fin 512, s.mem "candidate_vmul_22" (g.val * 512 + i.val) = fp zero32

private theorem dot_zero {m k n : Nat} (rest : Algebra Word)
    (lhs : Values Word .real [m,k]) (rhs : Values Word .real [k,n]) (i : TileIndex [m,n])
    (left : ∀ lane : Fin k, lhs (i.1,lane,PUnit.unit) = store32 zero32)
    (right : ∀ lane : Fin k, rhs (lane,i.2.1,PUnit.unit) = store32 zero32) :
    Cell.mk .real ((model rest).cast none .fp32 .real
      (values (scalar (arithmetic rest)) .fp32 .fp32 [] lhs rhs i)) = fp zero32 := by
  rcases i with ⟨row,col,⟨⟩⟩
  have dot : values (scalar (arithmetic rest)) .fp32 .fp32 [] lhs rhs (row,col,PUnit.unit) =
      store32 zero32 := by
    simp only [values,dot_zero_literal]
    apply foldl_fixed
    intro lane _
    rw [left lane, right lane]
    change store32 (FP.add .ieeeValue zero32 (FP.mul .ieeeValue zero32 zero32)) = store32 zero32
    exact congrArg store32 (by decide +kernel :
      FP.add .ieeeValue zero32 (FP.mul .ieeeValue zero32 zero32) = zero32)
  rw [dot]
  rfl

private theorem words (rest : Algebra Word) (m n : Nat) (s : State Word)
    (g : Fin 8) (axes : Axes m n s) (colsFit : n ≤ 128)
    (left : LeftRows s)
    (right : MemoryAs s "candidate_vto_copy_34" 524288 (fun _ => fp zero32))
    (i : TileIndex [m,n]) (first : i.1.val = 0) :
    (work rest m n s g.val axes).val.mem "candidate_vbmm_3" (address g.val i) = fp zero32 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_3" (address g.val) _ _ i (injective_address m n g.val colsFit)]
  try dsimp only
  have gh := g.isLt
  have ch : i.2.1.val < 128 := i.2.1.isLt.trans_le colsFit
  have lhs (l : Fin 512) :
      (let x := g.val%8*131072+i.1.val*512+l.val
       (s.mem "candidate_vmul_22" (x/512%256*4096+x/131072%8*512+x%512)).read .real) =
        store32 zero32 := by
    let x := g.val%8*131072+i.1.val*512+l.val
    have lh := l.isLt
    change (s.mem "candidate_vmul_22" (x/512%256*4096+x/131072%8*512+x%512)).read .real = _
    have same : x/512%256*4096+x/131072%8*512+x%512 = g.val * 512 + l.val := by
      dsimp only [x]
      rw [first]
      omega
    rw [same,left g l,read_fp]
  have rhs (l : Fin 512) :
      (let x := g.val % 8 * 65536 + l.val * 128 + i.2.1.val
       (s.mem "candidate_vto_copy_34" (x / 65536 % 8 * 65536 + x % 128 * 512 + x / 128 % 512)).read .real) =
        store32 zero32 := by
    let x := g.val % 8 * 65536 + l.val * 128 + i.2.1.val
    have lh := l.isLt
    change (s.mem "candidate_vto_copy_34"
      (x / 65536 % 8 * 65536 + x % 128 * 512 + x / 128 % 512)).read .real = _
    rw [right _ (by omega), read_fp]
  exact dot_zero rest _ _ i lhs rhs

private theorem frame (rest : Algebra Word) (s : State Word)
    (g : Nat) (axes : Axes 256 128 s) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_3" ∨ ∀ i : TileIndex [256,128], off ≠ address g i) :
    (work rest 256 128 s g axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_3" (address g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

def FirstRows (s : State Word) : Prop :=
  ∀ (g : Fin 8) (lane : Fin 128),
    s.mem "candidate_vbmm_3" (g.val * 32768 + lane.val) = fp zero32

private structure Progress (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : Axes 256 128 a
  data : ∀ (head : Fin 8) (lane : Fin 128), head.val < g →
    a.mem "candidate_vbmm_3" (head.val * 32768 + lane.val) = fp zero32
  frame : ∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_3" ∨ 262144 ≤ off → a.mem r off = s.mem r off

attribute [local irreducible] prepare work in
theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (value : ∀ g : Fin 8, ∀ i : Fin 512,
      s.mem "candidate_vmul_22" (g.val * 512 + i.val) = fp zero32)
    (weights : MemoryAs s "candidate_vto_copy_34" 524288 (fun _ => fp zero32))
    (valueFit : 1048576 ≤ b "candidate_vmul_22") (weightFit : 524288 ≤ b "candidate_vto_copy_34")
    (outFit : 262144 ≤ b "candidate_vbmm_3") :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 520).take 4) s t ∧ FirstRows t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_3" ∨ 262144 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest 256 128 s
  have first : Trace (model rest) b (start 256 128) s a.val :=
    ⟨a.property,safePrepare rest 256 128 s b⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have init : Progress s 0 a.val :=
    ⟨prepared rest 256 128 s,fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _ => congrFun (congrFun same r) off⟩
  have advance (g : Nat) (z : State Word) (live : g < 8) (valid : Progress s g z) :
      ∃ t, Trace (model rest) b (body 256 128) (z.setReg "r97_group" .nat [] (fun _ => g)) t ∧
        Progress s (g + 1) t := by
    let t := work rest 256 128 z g valid.axes
    have traced : Trace (model rest) b (body 256 128) (z.setReg "r97_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property,safeWork rest 256 128 z g valid.axes b (Nat.le_refl _) (Nat.le_refl _) live valueFit weightFit outFit⟩
    have v : LeftRows z := fun h i =>
      (valid.frame "candidate_vmul_22" _ (Or.inl (by decide))).trans (value h i)
    have w := memory_preserve valid.frame (by decide : ("candidate_vto_copy_34" : RegionName) ≠ "candidate_vbmm_3") weights
    refine ⟨t.val,traced,stableAxes rest 256 128 z g valid.axes,?_,?_⟩
    · intro head lane done
      by_cases before : head.val < g
      · have lh := lane.isLt
        have outside (i : TileIndex [256,128]) : head.val * 32768 + lane.val ≠ address g i := by
          unfold address
          omega
        exact (frame rest z g valid.axes "candidate_vbmm_3" _ (Or.inr outside)).trans (valid.data head lane before)
      · have current : head.val = g := by omega
        let i : TileIndex [256,128] := (0,lane,PUnit.unit)
        have matched : address g i = head.val * 32768 + lane.val := by simp [address,i,current]
        rw [← matched]
        exact words rest 256 128 z ⟨g,live⟩ valid.axes (Nat.le_refl _) v w i rfl
    · intro r off safe
      have away : r ≠ "candidate_vbmm_3" ∨ ∀ i : TileIndex [256,128], off ≠ address g i := by
        refine safe.imp_right (fun far i => ?_)
        have hr := i.1.isLt
        have hc := i.2.1.isLt
        unfold address
        omega
      exact (frame rest z g valid.axes r off away).trans (valid.frame r off safe)
  obtain ⟨t,tail,done⟩ := indexed_loop (model rest) b "r97_group" 8 (body 256 128)
    (Progress s) a.val init advance
  rw [← code_exact, split]
  exact ⟨t,first.concat tail,fun g l => done.data g l g.isLt,done.frame⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.HeadRun
