import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate49MatrixWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessAbsorbedQuery

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.AbsorbedQuery
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (bf16)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def coefficient (active : Bool) : FP.Value .bf16 := if active then keyWord else plus16

private theorem query_address (group r l : Nat) (groupFit : group < 8) (rowFit : r < 256)
    (laneFit : l < 128) :
    ((((group%8*32768+r*128+l)/128%256)*1024+((group%8*32768+r*128+l)/32768%8)*128+(group%8*32768+r*128+l)%128)/131072%2*196608+((group%8*32768+r*128+l)/128%256)%128*1536+((group%8*32768+r*128+l)/32768%8)*192+(group%8*32768+r*128+l)%128) = r / 128 * 196608 + r % 128 * 1536 + group * 192 + l := by
  rw [Nat.mod_eq_of_lt groupFit]
  have lane : (group * 32768 + r * 128 + l) % 128 = l := by omega
  have row : (group * 32768 + r * 128 + l) / 128 % 256 = r := by omega
  have groupIndex : (group * 32768 + r * 128 + l) / 32768 % 8 = group := by omega
  rw [lane, row, groupIndex]
  have withinRow : group * 128 + l < 1024 := by omega
  have remainderFit : r % 128 * 1024 + group * 128 + l < 131072 := by omega
  have rowBlock : (r * 1024 + group * 128 + l) / 131072 = r / 128 := by omega
  rw [rowBlock, Nat.mod_eq_of_lt (show r / 128 < 2 by omega)]

private theorem weight_address (group l c : Nat) (groupFit : group < 8) (laneFit : l < 128)
    (columnFit : c < 512) :
    ((group%8*65536+l*512+c)/65536%8*131072+(group%8*65536+l*512+c)/512%128*512+(group%8*65536+l*512+c)%512) = group * 131072 + l * 512 + c := by
  omega

theorem wordsCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate49 rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 512)
    (groupFit : group < 8)
    (inputs : MemoryAs s "candidate_vmm_1" 393216
      (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0)))))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWord else plus16)))
    (i : TileIndex [rows,cols]) :
    (workCandidate49 rest rows cols s group axes).val.mem "candidate_vbmm"
        (group * 131072 + i.1.val * 512 + i.2.1.val) =
      bf (coefficient (decide (i.2.1.val = 0))) := by
  simp only [workCandidate49]
  erw [State.scatter_readback (shape := [rows,cols]) "candidate_vbmm"
    (fun j => group * 131072 + j.1.val * 512 + j.2.1.val) _ _ i (injCandidate49 rows cols group colsFit)]
  try dsimp only
  let r := i.1.val
  let c := i.2.1.val
  have hr : r < 256 := i.1.isLt.trans_le rowsFit
  have hc : c < 512 := i.2.1.isLt.trans_le colsFit
  have lhs (lane : Fin 128) :
      (let l := lane.val; (s.mem "candidate_vmm_1" ((((group%8*32768+r*128+l)/128%256)*1024+((group%8*32768+r*128+l)/32768%8)*128+(group%8*32768+r*128+l)%128)/131072%2*196608+((group%8*32768+r*128+l)/128%256)%128*1536+((group%8*32768+r*128+l)/32768%8)*192+(group%8*32768+r*128+l)%128)).read .bf16) =
        store16 (FPWitness.queryHead (decide (lane.val = 0))) := by
    dsimp only
    rw [query_address group r lane.val groupFit hr lane.isLt]
    rw [inputs _ (by omega), read_bf]
    rw [show (r / 128 * 196608 + r % 128 * 1536 + group * 192 + lane.val) % 192 = lane.val by omega]
  have rhs (lane : Fin 128) :
      (let l := lane.val; (s.mem "candidate_vto_copy_5" ((group%8*65536+l*512+c)/65536%8*131072+(group%8*65536+l*512+c)/512%128*512+(group%8*65536+l*512+c)%512)).read .bf16) =
        store16 (coefficient (decide (c = 0 ∧ lane.val = 0))) := by
    dsimp only
    rw [weight_address group lane.val c groupFit lane.isLt hc]
    rw [weights _ (by omega), read_bf]
    have select : ((group * 131072 + lane.val * 512 + c) / 512 % 256 = 0 ∧
      (group * 131072 + lane.val * 512 + c) % 512 = 0) ↔ c = 0 ∧ lane.val = 0 := by omega
    by_cases h : c = 0 ∧ lane.val = 0
    · rw [if_pos (select.mpr h), decide_eq_true h]
      rfl
    · rw [if_neg (fun known => h (select.mp known)), decide_eq_false h]
      rfl
  by_cases firstColumn : i.2.1.val = 0
  · rw [decide_eq_true firstColumn]
    change _ = bf keyWord
    apply FPWitness.absorbed_query rest (show 0 < 128 by decide) _ _ _
    · simpa [r, FPWitness.queryHead] using lhs (0 : Fin 128)
    · simpa [c, coefficient, firstColumn] using rhs (0 : Fin 128)
    · intro l off
      simpa [FPWitness.queryHead, off] using lhs l
    · intro l off
      simpa [coefficient, off] using rhs l
  · rw [decide_eq_false firstColumn]
    change _ = bf plus16
    apply local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.bf16 rest (show 0 < 128 by decide) _ _ _
    intro l
    have read := congrArg₂ (fun (x y : Word) => FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue x.bf) (FP.cast .fp32 .ieeeValue y.bf)) (lhs l) (rhs l)
    have mod128 (j : Nat) : j % 256 % 128 = j % 128 := by omega
    dsimp only [r,c] at read ⊢
    simp only [mod128] at read
    refine read.trans ?_
    have disabled : ¬ (c = 0 ∧ l.val = 0) := fun h => firstColumn h.1
    rw [decide_eq_false disabled]
    by_cases leading : l.val = 0
    · rw [decide_eq_true leading]
      decide +kernel
    · rw [decide_eq_false leading]
      decide +kernel

private def writeAddress (group : Nat) (i : TileIndex [256,512]) :=
  group * 131072 + i.1.val * 512 + i.2.1.val

private theorem frame (rest : Algebra Word) (s : State Word)
    (group : Nat) (axes : AxesCandidate49 256 512 s) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm" ∨ ∀ i : TileIndex [256,512], off ≠ writeAddress group i) :
    (workCandidate49 rest 256 512 s group axes).val.mem r off = s.mem r off := by
  simp only [workCandidate49]
  exact State.scatter_frame "candidate_vbmm" (writeAddress group) _ _ r off
    (outside.imp_right fun h i _ => h i) _

def outputWord (off : Nat) : Cell Word := bf (coefficient (decide (off % 512 = 0)))

private structure Progress (s : State Word) (group : Nat) (a : State Word) : Prop where
  axes : AxesCandidate49 256 512 a
  data : MemoryAs a "candidate_vbmm" (group * 131072) outputWord
  frame : ∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm" ∨ 1048576 ≤ off → a.mem r off = s.mem r off

private theorem prepare_memory (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepareCandidate49 rest rows cols s).val.mem = s.mem := by
  unfold prepareCandidate49
  rfl

attribute [local irreducible] prepareCandidate49 workCandidate49 in
theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (queries : MemoryAs s "candidate_vmm_1" 393216
      (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0)))))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWord else plus16)))
    (queryFit : 393216 ≤ b "candidate_vmm_1") (weightFit : 1048576 ≤ b "candidate_vto_copy_5")
    (outFit : 1048576 ≤ b "candidate_vbmm") :
    ∃ t, Trace (model rest) b ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 256).take 4) s t ∧
      MemoryAs t "candidate_vbmm" 1048576 outputWord ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm" ∨ 1048576 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepareCandidate49 rest 256 512 s
  have first : Trace (model rest) b (startCandidate49 256 512) s a.val :=
    ⟨a.property, safePrepareCandidate49 rest 256 512 s b⟩
  have same : a.val.mem = s.mem := prepare_memory rest 256 512 s
  have start : Progress s 0 a.val :=
    ⟨preparedCandidate49 rest 256 512 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _ => congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g < 8) (valid : Progress s g p) :
      ∃ t, Trace (model rest) b (bodyCandidate49 256 512)
        (p.setReg "r49_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := workCandidate49 rest 256 512 p g valid.axes
    have step : Trace (model rest) b (bodyCandidate49 256 512)
        (p.setReg "r49_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, safeWorkCandidate49 rest 256 512 p g valid.axes b
        (Nat.le_refl _) (Nat.le_refl _) live queryFit weightFit outFit⟩
    have left := memory_preserve valid.frame (by decide : ("candidate_vmm_1" : RegionName) ≠ "candidate_vbmm") queries
    have right := memory_preserve valid.frame (by decide : ("candidate_vto_copy_5" : RegionName) ≠ "candidate_vbmm") weights
    refine ⟨t.val,step,stableAxesCandidate49 rest 256 512 p g valid.axes,?_,?_⟩
    · intro off inside
      by_cases previous : off < g * 131072
      · have away (i : TileIndex [256,512]) : off ≠ writeAddress g i := by
          unfold writeAddress
          omega
        exact (frame rest p g valid.axes "candidate_vbmm" off (Or.inr away)).trans
          (valid.data off previous)
      · let localOffset := off - g * 131072
        have fits : localOffset < 131072 := by unfold localOffset; omega
        let i := FP.DenseTile.matrixIndex 256 512 localOffset fits
        have rowColumn : i.1.val * 512 + i.2.1.val = localOffset := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using FP.DenseTile.matrixIndex_offset 256 512 localOffset fits
        have offset : writeAddress g i = off := by unfold writeAddress; unfold localOffset at rowColumn; omega
        have lane : off % 512 = i.2.1.val := by
          have hc := i.2.1.isLt
          unfold writeAddress at offset
          omega
        rw [outputWord, lane, ← offset]
        exact wordsCandidate49 rest 256 512 p g valid.axes (Nat.le_refl _) (Nat.le_refl _) live left right i
    · intro r off outside
      have away : r ≠ "candidate_vbmm" ∨ ∀ i : TileIndex [256,512], off ≠ writeAddress g i := by
        refine outside.imp_right (fun far i => ?_)
        have row := i.1.isLt
        have col := i.2.1.isLt
        unfold writeAddress
        omega
      exact (frame rest p g valid.axes r off away).trans (valid.frame r off outside)
  obtain ⟨t, tail, finished⟩ := indexed_loop (model rest) b "r49_group" 8
    (bodyCandidate49 256 512) (Progress s) a.val start advance
  rw [← widthCandidate49_exact, splitCandidate49]
  exact ⟨t, first.concat tail, finished.data, finished.frame⟩

#axiomsClean wordsCandidate49
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessAbsorbedQuery
