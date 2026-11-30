import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalOutputBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original60OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original61OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original62OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalValueRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open BufferBounds (bounds)
open OriginalOutputBinding (names)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000

private abbrev limits := sourceBounds names bounds

private theorem bind {M : Algebra Word} {s t : State Word} {a b : List ComputeStmt}
    (ran : Trace (model M) limits a s t) (same : a = b) : Trace (model M) limits b s t := same ▸ ran

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace (model M) limits code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word := by
  intro i hi
  exact (preserved (model M) r i code readonly s t ran.ran).trans (data i hi)

attribute [local irreducible] runOriginal59 in
private theorem narrow_at (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144) (positive : 0 < rows) (weights : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (model M) limits (widthOriginal59 rows).surfaceBody s t ∧
      t.mem "vto_copy_21" 0 = bf nan16 := by
  let a := runOriginal59 M rows s
  have cap := fit.trans (by decide +kernel : 262144 ≤ limits "vto_copy_21")
  exact ⟨a.val, ⟨a.property, safeOriginal59 M rows s limits (by decide +kernel) fit cap⟩,
    OriginalValueWords.narrow M rows s positive weights⟩

private structure Progress (s : State Word) (g : Nat) (p : State Word) : Prop where
  axes : AxesOriginal60 128 128 p
  first : 0 < g → p.mem "vbmm_1" 0 = bf nan16
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "vbmm_1" → p.mem r i = s.mem r i

attribute [local irreducible] prepareOriginal60 workOriginal60 in
private theorem multiply (M : Algebra Word) (s : State Word)
    (probability : s.mem "vto_copy_21" 0 = bf nan16)
    (keys : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (model M) limits original60.surfaceBody s t ∧ t.mem "vbmm_1" 0 = bf nan16 := by
  let a := prepareOriginal60 M 128 128 s
  have setup : Trace (model M) limits (startOriginal60 128 128) s a.val :=
    ⟨a.property, safePrepareOriginal60 M 128 128 s limits⟩
  have same : a.val.mem = s.mem := by
    unfold a prepareOriginal60
    rfl
  have initial : Progress s 0 a.val :=
    ⟨preparedOriginal60 M 128 128 s, fun h => False.elim (Nat.not_lt_zero _ h),
      fun r i _ => congrFun (congrFun same r) i⟩
  have advance (g : Nat) (p : State Word) (live : g < 16) (known : Progress s g p) :
      ∃ t, Trace (model M) limits (bodyOriginal60 128 128)
        (p.setReg "r60_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := workOriginal60 M 128 128 p g known.axes
    have ran : Trace (model M) limits (bodyOriginal60 128 128)
        (p.setReg "r60_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, safeWorkOriginal60 M 128 128 p g known.axes limits (by decide) (by decide) live
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    refine ⟨t.val, ran, stableAxesOriginal60 M 128 128 p g known.axes, ?_, ?_⟩
    · intro _
      by_cases first : g = 0
      · subst g
        have pWeight := (known.frame "vto_copy_21" 0 (by decide)).trans probability
        have keyRead : MemoryAs p "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) :=
          fun i hi => (known.frame "vmm_3" i (by decide)).trans (keys i hi)
        exact OriginalValueWords.value M 128 128 p known.axes (by decide) (by decide) (by decide) pWeight keyRead
      · have away (i : TileIndex [128,128]) : 0 ≠ outputAddressOriginal60 g i := by
          unfold outputAddressOriginal60
          omega
        exact (outputFrameOriginal60 M p g known.axes "vbmm_1" 0 (Or.inr away)).trans (known.first (by omega))
    · intro r i outside
      exact (outputFrameOriginal60 M p g known.axes r i (Or.inl outside)).trans (known.frame r i outside)
  obtain ⟨t, remainder, seen⟩ := indexed_loop (model M) limits "r60_group" 16
    (bodyOriginal60 128 128) (Progress s) a.val initial advance
  rw [← widthOriginal60_exact, splitOriginal60]
  exact ⟨t, setup.concat remainder, seen.first (by decide)⟩

attribute [local irreducible] prepareOriginal61 workOriginal61 in
private theorem project (M : Algebra Word) (s : State Word)
    (input : s.mem "vbmm_1" 0 = bf nan16)
    (weights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits original61.surfaceBody s t ∧ t.mem "vmm_4" 0 = bf nan16 := by
  let a := prepareOriginal61 M 131072 16384 256 512 s
  let axes := preparedOriginal61 M 131072 16384 256 512 s
  let t := workOriginal61 M 131072 16384 256 512 a.val axes
  have started : Trace (model M) limits (startOriginal61 131072 16384 256 512) s a.val :=
    ⟨a.property, safePrepareOriginal61 M 131072 16384 256 512 s limits⟩
  have done : Trace (model M) limits (bodyOriginal61 131072 16384 256 512) a.val t.val :=
    ⟨t.property, safeWorkOriginal61 M 131072 16384 256 512 a.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩
  have same : a.val.mem = s.mem := by
    unfold a prepareOriginal61
    rfl
  have words : MemoryAs a.val "vto_copy_6" 524288 (fun _ => bf plus16) := by
    intro i hi
    rw [same]
    exact weights i hi
  have first : a.val.mem "vbmm_1" 0 = bf nan16 := by
    rw [same, input]
  rw [← widthOriginal61_exact, splitOriginal61]
  exact ⟨t.val, started.concat done,
    OriginalValueWords.projection M 256 512 a.val axes (by decide) (by decide) (by decide) first words⟩

attribute [local irreducible] runOriginal62 in
private theorem copy_at (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (positive : 0 < rows) (value : s.mem "vmm_4" 0 = bf nan16) :
    ∃ t, Trace (model M) limits (widthOriginal62 rows).surfaceBody s t ∧ t.mem "out" 0 = bf nan16 := by
  let t := runOriginal62 M rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "out")
  exact ⟨t.val, ⟨t.property, safeOriginal62 M rows s limits (by decide +kernel) fit cap⟩,
    stageWordsOriginal62 M rows s positive value⟩

private theorem donor_source :
    original59.surfaceBody ++ (original60.surfaceBody ++ (original61.surfaceBody ++ original62.surfaceBody)) =
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 313).take 21) := rfl

private theorem donor (M : Algebra Word) (s : State Word) (probability : s.mem "vsoftmax" 0 = fp nan32)
    (keys : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (outputWeights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 313).take 21) s t ∧
      t.mem "out" 0 = bf nan16 := by
  obtain ⟨a, narrow, input⟩ := narrow_at M s 262144 (Nat.le_refl _) (by decide) probability
  have narrowed := bind narrow (congrArg ComputeKernel.surfaceBody widthOriginal59_exact)
  obtain ⟨b, value, word⟩ := multiply M a input (keep narrowed (by decide +kernel) keys)
  obtain ⟨c, final, written⟩ := project M b word
    (keep (narrowed.concat value) (by decide +kernel) outputWeights)
  obtain ⟨t, copied, observed⟩ := copy_at M c 131072 (Nat.le_refl _) (by decide) written
  have copy := bind copied (congrArg ComputeKernel.surfaceBody widthOriginal62_exact)
  exact ⟨t, bind (narrowed.concat (value.concat (final.concat copy))) donor_source, observed⟩

private theorem read_source {s : State Word} {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (same : names.symm.regions r = r) (data : MemoryAs s r n f) :
    MemoryAs (relabel names.symm s) r n f := by
  intro i hi
  have eq := relabel_mem names.symm s r i
  rw [same] at eq
  exact eq.trans (data i hi)

theorem execute (M : Algebra Word) (s : State Word) (probability : s.mem "vsoftmax" 0 = fp nan32)
    (keys : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (weights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds ((Kernels.original.surfaceBody.drop 382).take 21) s t ∧
      t.mem "out" 0 = bf nan16 := by
  have at0 := relabel_mem names.symm s "vsoftmax" 0
  change (relabel names.symm s).mem "vsoftmax" 0 = s.mem "vsoftmax" 0 at at0
  obtain ⟨t, trace, word⟩ := donor M (relabel names.symm s) (at0.trans probability)
    (read_source (by decide +kernel) keys) (read_source (by decide +kernel) weights)
  obtain ⟨ran, safe⟩ := OriginalOutputBinding.bind.transfer (model M) bounds s t trace.ran trace.safe
  have observed := relabel_mem names t "out" 0
  change (relabel names t).mem "out" 0 = t.mem "out" 0 at observed
  exact ⟨relabel names t, ⟨ran, safe⟩, observed.trans word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalValueRun
