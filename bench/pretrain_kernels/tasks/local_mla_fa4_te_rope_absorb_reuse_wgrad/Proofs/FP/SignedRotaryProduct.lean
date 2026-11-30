import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.RotaryDot52
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.RotaryDotWords
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.SignedRotaryProduct
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.RotaryDot52
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def Wide (s : State Word) (r : RegionName) (n : Nat) : Prop :=
  ∀ i < n, ∃ negative : Bool, s.mem r i = fp (FP.Value.zero .fp32 negative)

theorem readWide {s : State Word} {r : RegionName} {n : Nat} (w : Wide s r n) (i : Nat) (hi : i < n) :
    IsZero ((s.mem r i).read .real).f32 := by
  obtain ⟨sign, cell⟩ := w i hi
  rw [cell, read_fp]
  exact ⟨sign, rfl⟩

private theorem wordAt (rest : Algebra Word) (n0 n1 rows cols : Nat)
    (s : State Word) (g : Nat) (axes : AxesCandidate55 rows cols s) (_ : rows ≤ 128) (colFit : cols ≤ 128)
    (left : Wide s "candidate_vto_copy_20" 65536) (right : Wide s "candidate_vto_copy_21" 8192)
    (stride : n0 = 8192) (i : TileIndex [rows,cols]) :
    (workCandidate55 rest n0 n1 rows cols s g axes).val.mem "candidate_vbmm_1" (addressedCandidate55 n1 g i) = fp zero32 := by
  simp only [workCandidate55]
  erw [State.scatter_readback "candidate_vbmm_1" (addressedCandidate55 n1 g) _ _ i
    (injCandidate55 rows cols n1 g colFit)]
  try dsimp only
  simp only [stride, canonical_fp32_load]
  apply congrArg (Cell.mk .real)
  apply local_mla_fa4_te_rope_thd_absorb_fwd.RotaryDotWords.candidate_score rest
  · intro lane
    apply readWide left _ (by omega)
  · intro lane
    apply readWide right _ (by omega)

theorem signedAt (rest : Algebra Word) (b : RegionName→Nat) (n0 n1 : Nat) (s : State Word)
    (left : Wide s "candidate_vto_copy_20" 65536)
    (right : Wide s "candidate_vto_copy_21" 8192)
    (leftFit : 65536≤b "candidate_vto_copy_20") (rightFit : 8192≤b "candidate_vto_copy_21") (outFit : 131072≤b "candidate_vbmm_1")
    (eq_n0 : n0=8192) (eq_n1 : n1=16384) :
    ∃ t, Trace (model rest) b (widthCandidate55 n0 n1 128 128).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_1" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_1" 131072 (fun _=>fp zero32) := by
  let a := prepareCandidate55 rest n0 n1 128 128 s
  have first : Trace (model rest) b (startCandidate55 n0 n1 128 128) s a.val :=
    ⟨a.property,safePrepareCandidate55 rest n0 n1 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate55; rfl
  have start : ScoreProgressCandidate55 s 0 a.val :=
    ⟨preparedCandidate55 rest n0 n1 128 128 s,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<8) (valid : ScoreProgressCandidate55 s g p) :
      ∃ t, Trace (model rest) b (bodyCandidate55 n0 n1 128 128) (p.setReg "r52_group" .nat [] (fun _=>g)) t ∧
        ScoreProgressCandidate55 s (g+1) t := by
    let t := workCandidate55 rest n0 n1 128 128 p g valid.axes
    have step : Trace (model rest) b (bodyCandidate55 n0 n1 128 128) (p.setReg "r52_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkCandidate55 rest n0 n1 128 128 p g valid.axes b
        (by decide) (by decide) live leftFit rightFit outFit eq_n0 eq_n1⟩
    have pLeft : Wide p "candidate_vto_copy_20" 65536 := fun j hj => by
      rw [valid.frame _ j (Or.inl (by decide : ("candidate_vto_copy_20" : RegionName) ≠ "candidate_vbmm_1"))]
      exact left j hj
    have pRight : Wide p "candidate_vto_copy_21" 8192 := fun j hj => by
      rw [valid.frame _ j (Or.inl (by decide : ("candidate_vto_copy_21" : RegionName) ≠ "candidate_vbmm_1"))]
      exact right j hj
    refine ⟨t.val,step,stableAxesCandidate55 rest n0 n1 128 128 p g valid.axes,?_,?_⟩
    · intro off inside
      by_cases previous : off<g*16384
      · have away (i : TileIndex [128,128]) : off≠addressedCandidate55 n1 g i := by
          unfold addressedCandidate55
          rw [eq_n1]
          omega
        exact (frameCandidate55 rest n0 n1 p g valid.axes "candidate_vbmm_1" off (Or.inr away)).trans (valid.observed off previous)
      · let offWithin := off-g*16384
        have within : offWithin<16384 := by unfold offWithin; omega
        let i := VeriTile.Triton.FP.DenseTile.matrixIndex 128 128 offWithin within
        have linear : i.1.val*128+i.2.1.val=offWithin := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using VeriTile.Triton.FP.DenseTile.matrixIndex_offset 128 128 offWithin within
        have loc : addressedCandidate55 n1 g i=off := by
          unfold addressedCandidate55
          rw [eq_n1]
          unfold offWithin at linear
          omega
        rw [←loc]
        exact wordAt rest n0 n1 128 128 p g valid.axes (by decide) (by decide)
          pLeft pRight eq_n0 i
    · intro r off outside
      have away : r≠"candidate_vbmm_1" ∨ ∀ i : TileIndex [128,128], off≠addressedCandidate55 n1 g i := by
        refine outside.imp_right (fun far i => ?_)
        unfold addressedCandidate55
        rw [eq_n1]
        have h1 := i.1.isLt
        have h2 := i.2.1.isLt
        omega
      exact (frameCandidate55 rest n0 n1 p g valid.axes r off away).trans (valid.frame r off outside)
  obtain ⟨t,tail,finished⟩ := indexed_loop (model rest) b "r52_group" 8
    (bodyCandidate55 n0 n1 128 128) (ScoreProgressCandidate55 s) a.val start advance
  rw [splitCandidate55]
  exact ⟨t,first.concat tail,finished.frame,finished.observed⟩

theorem execute (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : Wide s "candidate_vto_copy_20" 65536)
    (right : Wide s "candidate_vto_copy_21" 8192)
    (leftFit : 65536≤b "candidate_vto_copy_20") (rightFit : 8192≤b "candidate_vto_copy_21") (outFit : 131072≤b "candidate_vbmm_1") :
    ∃ t, Trace (model rest) b ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 270).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_1" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_1" 131072 (fun _=>fp zero32) := by
  rw [←widthCandidate55_exact]
  exact signedAt rest b 8192 16384 s left right leftFit rightFit outFit rfl rfl


#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.SignedRotaryProduct
