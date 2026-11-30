import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardValueZeros
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.HeadOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardHeadValues

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf read_bf model witnessRest indexed_loop canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ForwardValueDots (causal)
open ForwardValueWords (rowWord)
open HeadOutput (start body split Axes prepare prepared safePrepare work safeWork stableAxes value_head_off_first_lane)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 12000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] ForwardValueWords.rowWord
attribute [local irreducible] local_triton_router_cast.SourceGraph.Graph.values

private abbrev bounds := local_mla_fa4_absorb_fwd.WitnessInput.bounds
private abbrev surface := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev machine (rest : Algebra Word) := witnessRest (withKeyWidth (argument rest))

abbrev Packed (s : State Word) :=
  MemoryAs s "candidate_vcat_2" 1048576 (fun i => bf (rowWord (causal (i / 4096))))

abbrev HeadWeights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))

abbrev Output (s : State Word) :=
  MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16)

private def packOffset (i base : Nat) : Nat :=
  (((i / 512 % 8 * 128) + (i / 4096 % 256 - base)) % 1024) * 512 + i % 512

private theorem pack_bound (i base : Nat) : packOffset i base < 524288 := by
  unfold packOffset
  omega

private theorem pack_row (i base : Nat) (baseFits : base ≤ i / 4096 % 256)
    (alignment : base % 128 = 0) :
    causal (packOffset i base / 512) = causal (i / 4096) := by
  apply Fin.ext
  have col := Nat.mod_lt i (by decide : 0 < 512)
  simp only [causal, packOffset]
  omega

private theorem pack_words (M : Algebra Word) (rows : Nat) (s : State Word)
    (first : ForwardValueDots.Result s .first) (second : ForwardValueDots.Result s .second) :
    MemoryAs (OutputStage80.evaluate M rows s).val "candidate_vcat_2" rows
      (fun i => bf (rowWord (causal (i / 4096)))) := by
  intro i live
  simp only [OutputStage80.evaluate]
  rw [dense_at rows "candidate_vcat_2" _ _ i live]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  by_cases early : i / 4096 % 256 < 128
  · simp only [if_pos early]
    change Cell.mk .bf16 ((model M).cast none .bf16 .bf16 ((s.mem "candidate_vmm_4" (packOffset i 0)).read .bf16)) = _
    have cell : s.mem "candidate_vmm_4" (packOffset i 0) =
        bf (rowWord (causal (packOffset i 0 / 512))) := first _ (pack_bound i 0)
    rw [cell, read_bf]
    exact congrArg (fun row => bf (rowWord row)) (pack_row i 0 (Nat.zero_le _) rfl)
  · simp only [if_neg early]
    change Cell.mk .bf16 ((model M).cast none .bf16 .bf16 ((s.mem "candidate_vmm_6" (packOffset i 128)).read .bf16)) = _
    have cell : s.mem "candidate_vmm_6" (packOffset i 128) =
        bf (rowWord (causal (packOffset i 128 / 512))) := second _ (pack_bound i 128)
    rw [cell, read_bf]
    exact congrArg (fun row => bf (rowWord row)) (pack_row i 128 (by omega) rfl)

attribute [local irreducible] OutputStage80.evaluate in
theorem concatenate (rest : Algebra Word) (s : State Word)
    (first : ForwardValueDots.Result s .first) (second : ForwardValueDots.Result s .second) :
    ∃ t, Trace (backend rest) bounds ((surface.drop 426).take 5) s t ∧ Packed t := by
  let M := machine rest
  let t := OutputStage80.evaluate M 1048576 s
  have code : Trace (model M) bounds (OutputStage80.code 1048576).surfaceBody s t.val :=
    ⟨t.property, OutputStage80.safe M 1048576 s bounds
      (by decide +kernel) (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  exact ⟨t.val, pin code OutputStage80.code_exact, pack_words M 1048576 s first second⟩

private def addr {m n : Nat} (g : Nat) (i : TileIndex [m,n]) := g * 32768 + i.1.val * 128 + i.2.1.val

private theorem injective_addr (m n g : Nat) (fit : n ≤ 128) : Function.Injective (@addr m n g) := by
  intro a b same
  have ah := a.2.1.isLt
  have bh := b.2.1.isLt
  unfold addr at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem cell (rest : Algebra Word) (m n : Nat) (s : State Word)
    (g : Fin 8) (axes : Axes m n s) (fit : n ≤ 128)
    (left : Packed s) (right : HeadWeights s) (i : TileIndex [m,n]) :
    (work rest m n s g.val axes).val.mem "candidate_vbmm_3" (addr g.val i) = bf plus16 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_3" (addr g.val) _ _ i (injective_addr m n g.val fit)]
  try dsimp only
  refine local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.bf16 rest (show 0 < 512 by decide) _ _ i ?_
  intro lane
  let x := g.val % 8 * 131072 + i.1.val * 512 + lane.val
  let valueOffset := x / 512 % 256 * 4096 + x / 131072 % 8 * 512 + x % 512
  let y := g.val % 8 * 65536 + lane.val * 128 + i.2.1.val
  let weightOffset := y / 65536 % 8 * 131072 + y % 128 * 512 + y / 128 % 512 + 65536
  have gh := g.isLt
  have lh := lane.isLt
  have ch := i.2.1.isLt.trans_le fit
  have valueFits : valueOffset < 1048576 := by dsimp only [valueOffset]; omega
  let weightIndex := g.val * 131072 + i.2.1.val * 512 + lane.val + 65536
  have atWeight : weightOffset = weightIndex := by
    dsimp only [weightOffset, y, weightIndex]
    omega
  have weightFits : weightOffset < 1048576 := by
    rw [atWeight]
    dsimp only [weightIndex]
    omega
  have inactive : ¬(weightIndex / 512 % 256 = 0 ∧ weightIndex % 512 = 0) :=
    fun h => value_head_off_first_lane g.val i.2.1.val lane.val ch lh h.1
  change FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_2" valueOffset).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_5" weightOffset).read .bf16).bf) = zero32
  rw [left valueOffset valueFits, right weightOffset weightFits, atWeight]
  simp only [if_neg inactive, read_bf]
  change FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (rowWord (causal (valueOffset / 4096))))
    (FP.cast .fp32 .ieeeValue plus16) = zero32
  rw [show FP.cast .fp32 .ieeeValue plus16 = zero32 by decide +kernel]
  exact ForwardValueZeros.times_zero (causal (valueOffset / 4096))

private theorem frame (rest : Algebra Word) (s : State Word) (g : Nat) (axes : Axes 256 128 s)
    (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_3" ∨ ∀ i : TileIndex [256,128], off ≠ addr g i) :
    (work rest 256 128 s g axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_3" (addr g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

private structure Progress (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : Axes 256 128 a
  data : ∀ (head : Fin 8) (i : TileIndex [256,128]), head.val < g →
    a.mem "candidate_vbmm_3" (addr head.val i) = bf plus16
  frame : ∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_3" ∨ 262144 ≤ off → a.mem r off = s.mem r off

attribute [local irreducible] prepare work in
theorem project (rest : Algebra Word) (s : State Word) (value : Packed s) (weights : HeadWeights s) :
    ∃ t, Trace (backend rest) bounds ((surface.drop 431).take 4) s t ∧ Output t := by
  let M := machine rest
  let a := prepare M 256 128 s
  have first : Trace (model M) bounds (start 256 128) s a.val :=
    ⟨a.property, safePrepare M 256 128 s bounds⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have init : Progress s 0 a.val :=
    ⟨prepared M 256 128 s, fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _ => congrFun (congrFun same r) off⟩
  have advance (g : Nat) (z : State Word) (live : g < 8) (valid : Progress s g z) :
      ∃ t, Trace (model M) bounds (body 256 128) (z.setReg "r81_group" .nat [] (fun _ => g)) t ∧
        Progress s (g + 1) t := by
    let t := work M 256 128 z g valid.axes
    have ran : Trace (model M) bounds (body 256 128) (z.setReg "r81_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, safeWork M 256 128 z g valid.axes bounds (Nat.le_refl _) (Nat.le_refl _) live
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    have v : Packed z := fun i inside =>
      (valid.frame "candidate_vcat_2" i (Or.inl (by decide))).trans (value i inside)
    have w : HeadWeights z := fun i inside =>
      (valid.frame "candidate_vto_copy_5" i (Or.inl (by decide))).trans (weights i inside)
    refine ⟨t.val, ran, stableAxes M 256 128 z g valid.axes, ?_, ?_⟩
    · intro head i done
      by_cases before : head.val < g
      · have outside (j : TileIndex [256,128]) : addr head.val i ≠ addr g j := by
          have ir := i.1.isLt
          have ic := i.2.1.isLt
          have jr := j.1.isLt
          have jc := j.2.1.isLt
          unfold addr
          omega
        exact (frame M z g valid.axes "candidate_vbmm_3" _ (Or.inr outside)).trans (valid.data head i before)
      · have current : head.val = g := by omega
        rw [current]
        exact cell M 256 128 z ⟨g,live⟩ valid.axes (Nat.le_refl _) v w i
    · intro r off safe
      have away : r ≠ "candidate_vbmm_3" ∨ ∀ i : TileIndex [256,128], off ≠ addr g i := by
        refine safe.imp_right (fun far i => ?_)
        have hr := i.1.isLt
        have hc := i.2.1.isLt
        unfold addr
        omega
      exact (frame M z g valid.axes r off away).trans (valid.frame r off safe)
  obtain ⟨t, tail, done⟩ := indexed_loop (model M) bounds "r81_group" 8 (body 256 128)
    (Progress s) a.val init advance
  have data : Output t := by
    intro offset inside
    let head : Fin 8 := ⟨offset / 32768, by omega⟩
    let row : Fin 256 := ⟨offset / 128 % 256, Nat.mod_lt _ (by decide)⟩
    let col : Fin 128 := ⟨offset % 128, Nat.mod_lt _ (by decide)⟩
    let i : TileIndex [256,128] := (row,col,PUnit.unit)
    have loc : addr head.val i = offset := by
      dsimp only [addr, head, row, col, i]
      omega
    exact loc ▸ done.data head i head.isLt
  exact ⟨t, pin (pin (first.concat tail) (split 256 128).symm) HeadOutput.code_exact, data⟩

private theorem layout :
    (surface.drop 426).take 5 ++ (surface.drop 431).take 4 = (surface.drop 426).take 9 := rfl

theorem execute (rest : Algebra Word) (s : State Word)
    (first : ForwardValueDots.Result s .first) (second : ForwardValueDots.Result s .second)
    (headWeights : HeadWeights s) :
    ∃ t, Trace (backend rest) bounds ((surface.drop 426).take 9) s t ∧ Output t := by
  obtain ⟨a, packed, values⟩ := concatenate rest s first second
  obtain ⟨t, headRun, heads⟩ := project rest a values (keep packed (by decide +kernel) headWeights)
  exact ⟨t, pin (packed.concat headRun) layout, heads⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardHeadValues
