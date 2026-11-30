import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotaryDotBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotaryPacked
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.RotaryDot52
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotaryScore

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp model canonical_fp32_load read_fp indexed_loop)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open RotaryDot52
open CandidateRotaryDotBinding (names)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := sourceBounds names bounds

private def Query (s : State Word) : Prop :=
  ∀ (g : Fin 8) (lane : Fin 64),
    s.mem "candidate_vto_copy_20" (g.val * 8192 + lane.val) = fp zero32

private def Key (s : State Word) : Prop :=
  MemoryAs s "candidate_vto_copy_21" 64 (fun _ => fp zero32)

private theorem score_at (M : Algebra Word) (s : State Word) (n0 n1 rows cols : Nat) (g : Fin 8)
    (axes : AxesCandidate55 rows cols s) (fit : cols ≤ 128) (fixed_n0 : n0 = 8192)
    (i : TileIndex [rows,cols]) (firstRow : i.1.val = 0) (firstColumn : i.2.1.val = 0)
    (left : Query s) (right : Key s) :
    (workCandidate55 M n0 n1 rows cols s g.val axes).val.mem "candidate_vbmm_1"
      (addressedCandidate55 n1 g.val i) = fp zero32 := by
  simp only [workCandidate55]
  erw [State.scatter_readback "candidate_vbmm_1" (addressedCandidate55 n1 g.val) _ _ i
    (injCandidate55 rows cols n1 g.val fit)]
  try dsimp only
  simp only [fixed_n0, canonical_fp32_load]
  have lhs (lane : Fin 64) :
      (let flat := g.val % 8 * 8192 + i.1.val * 64 + lane.val
       (s.mem "candidate_vto_copy_20"
        (flat / 8192 % 8 * 8192 + flat / 64 % 128 * 64 + flat % 64)).read .real) = store32 zero32 := by
    let flat := g.val % 8 * 8192 + i.1.val * 64 + lane.val
    have groupFit := g.isLt
    have laneFit := lane.isLt
    have index : flat / 8192 % 8 * 8192 + flat / 64 % 128 * 64 + flat % 64 =
        g.val * 8192 + lane.val := by
      dsimp only [flat]
      rw [firstRow]
      omega
    change (s.mem "candidate_vto_copy_20"
      (flat / 8192 % 8 * 8192 + flat / 64 % 128 * 64 + flat % 64)).read .real = _
    rw [index, left g lane, read_fp]
  have rhs (lane : Fin 64) :
      (let flat := g.val % 8 * 8192 + lane.val * 128 + i.2.1.val
       (s.mem "candidate_vto_copy_21" (flat % 128 * 64 + flat / 128 % 64)).read .real) = store32 zero32 := by
    let flat := g.val % 8 * 8192 + lane.val * 128 + i.2.1.val
    have laneFit := lane.isLt
    have index : flat % 128 * 64 + flat / 128 % 64 = lane.val := by
      dsimp only [flat]
      rw [firstColumn]
      omega
    change (s.mem "candidate_vto_copy_21" (flat % 128 * 64 + flat / 128 % 64)).read .real = _
    rw [index, right lane.val laneFit, read_fp]
  apply congrArg (Cell.mk .real)
  apply DotWords.zero_score M (show 0 < 64 by decide)
  · exact lhs
  · exact rhs

private theorem score (M : Algebra Word) (s : State Word) (n0 n1 rows cols : Nat) (g : Fin 8)
    (axes : AxesCandidate55 rows cols s) (row : 0 < rows) (col : 0 < cols) (fit : cols ≤ 128)
    (fixed_n0 : n0 = 8192) (left : Query s) (right : Key s) :
    (workCandidate55 M n0 n1 rows cols s g.val axes).val.mem "candidate_vbmm_1" (g.val * n1) =
      fp zero32 := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  have address : addressedCandidate55 n1 g.val i = g.val * n1 := by
    simp [addressedCandidate55, i]
  have word := score_at M s n0 n1 rows cols g axes fit fixed_n0 i rfl rfl left right
  exact address ▸ word

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : AxesCandidate55 128 128 t
  reads : ∀ h < g, t.mem "candidate_vbmm_1" (h * 16384) = fp zero32
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_1" → t.mem r i = s.mem r i

attribute [local irreducible] prepareCandidate55 workCandidate55 in
private theorem donor (M : Algebra Word) (s : State Word) (left : Query s) (right : Key s) :
    ∃ t, Trace (model M) limits (widthCandidate55 8192 16384 128 128).surfaceBody s t ∧
      (∀ g : Fin 8, t.mem "candidate_vbmm_1" (g.val * 16384) = fp zero32) := by
  let a := prepareCandidate55 M 8192 16384 128 128 s
  have initial : Trace (model M) limits (startCandidate55 8192 16384 128 128) s a.val :=
    ⟨a.property, safePrepareCandidate55 M 8192 16384 128 128 s limits⟩
  have same : a.val.mem = s.mem := by
    unfold a prepareCandidate55
    rfl
  have ready : Progress s 0 a.val :=
    ⟨preparedCandidate55 M 8192 16384 128 128 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r j _ => congrFun (congrFun same r) j⟩
  have advance (g : Nat) (s₁ : State Word) (live : g < 8) (data : Progress s g s₁) :
      ∃ t₁, Trace (model M) limits (bodyCandidate55 8192 16384 128 128)
        (s₁.setReg "r52_group" .nat [] (fun _ => g)) t₁ ∧ Progress s (g + 1) t₁ := by
    let t₁ := workCandidate55 M 8192 16384 128 128 s₁ g data.axes
    have ran : Trace (model M) limits (bodyCandidate55 8192 16384 128 128)
        (s₁.setReg "r52_group" .nat [] (fun _ => g)) t₁.val :=
      ⟨t₁.property, safeWorkCandidate55 M 8192 16384 128 128 s₁ g data.axes limits
        (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rfl rfl⟩
    refine ⟨t₁.val, ran, stableAxesCandidate55 M 8192 16384 128 128 s₁ g data.axes, ?_, ?_⟩
    · intro h inside
      by_cases previous : h < g
      · have outside (i : TileIndex [128,128]) : h * 16384 ≠ addressedCandidate55 16384 g i := by
          unfold addressedCandidate55
          omega
        exact (frameCandidate55 M 8192 16384 s₁ g data.axes "candidate_vbmm_1" _
          (Or.inr outside)).trans (data.reads h previous)
      · have current : h = g := by omega
        rw [current]
        have q : Query s₁ := fun head lane =>
          (data.frame "candidate_vto_copy_20" _ (by decide)).trans (left head lane)
        have k : Key s₁ := fun i hi =>
          (data.frame "candidate_vto_copy_21" i (by decide)).trans (right i hi)
        exact score M s₁ 8192 16384 128 128 ⟨g,live⟩ data.axes (by decide) (by decide) (by decide) rfl q k
    · intro r j outside
      exact (frameCandidate55 M 8192 16384 s₁ g data.axes r j (Or.inl outside)).trans (data.frame r j outside)
  obtain ⟨t, loop, observed⟩ := indexed_loop (model M) limits
    "r52_group" 8 (bodyCandidate55 8192 16384 128 128) (Progress s) a.val ready advance
  rw [splitCandidate55]
  exact ⟨t, initial.concat loop, fun g => observed.reads g.val g.isLt⟩

theorem execute (M : Algebra Word) (s : State Word)
    (left : CandidateRotaryPacked.QueryOrigin s)
    (right : MemoryAs s "candidate_vto_copy_29" 64 (fun _ => fp zero32)) :
    ∃ t, Trace (model M) bounds ((Kernels.candidate.surfaceBody.drop 315).take 4) s t ∧
      (∀ g : Fin 8, t.mem "candidate_vbmm_3" (g.val * 16384) = fp zero32) := by
  have q : Query (relabel names.symm s) := by
    intro g lane
    exact (relabel_mem names.symm s "candidate_vto_copy_28" _).trans (left g lane)
  have k : Key (relabel names.symm s) := by
    intro i hi
    exact (relabel_mem names.symm s "candidate_vto_copy_29" i).trans (right i hi)
  obtain ⟨t, ran, data⟩ := donor M (relabel names.symm s) q k
  rw [widthCandidate55_exact] at ran
  obtain ⟨executed, safe⟩ := CandidateRotaryDotBinding.bind.transfer (model M) bounds s t ran.ran ran.safe
  refine ⟨relabel names t, ⟨executed, safe⟩, ?_⟩
  intro g
  exact (relabel_mem names t "candidate_vbmm_1" _).trans (data g)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotaryScore
