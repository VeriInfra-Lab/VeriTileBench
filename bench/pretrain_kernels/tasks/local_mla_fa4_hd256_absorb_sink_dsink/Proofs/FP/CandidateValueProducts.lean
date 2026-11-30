import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate63OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate74OutputStep

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateValueProducts

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest projectionModel)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

namespace First

private theorem product_at (rest : Algebra Word)  (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate63 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤256)
    (left : MemoryAs s "candidate_vto_copy_25" 131072 (fun i => bf (CandidateValueWeights.word i))) (right : MemoryAs s "candidate_vbmm_1" 524288 (fun _=>bf plus16))
     (i : TileIndex [rows,cols]) (groupFit : g<8) :
    (workCandidate63 rest  rows cols s g axes).val.mem "candidate_vbmm_3" (outputAddressCandidate63 g i)=bf plus16 := by
  simp only [workCandidate63]
  erw [State.scatter_readback "candidate_vbmm_3" (outputAddressCandidate63 g) _ _ i (outputInjectiveCandidate63 rows cols g colsFit)]
  try dsimp only

  have a (l : Fin 128) :
      (s.mem "candidate_vto_copy_25" ((g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128)).read .bf16=store16 (CandidateValueWeights.word (g * 16384 + i.1.val * 128 + l.val)) := by
    have lFit := l.isLt
    have loc : (g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128= g * 16384 + i.1.val * 128 + l.val := by
      have rowFit := i.1.isLt
      omega
    rw [loc, left _ (by have rowFit := i.1.isLt; omega), read_bf]
  have b (l : Fin 128) :
      (s.mem "candidate_vbmm_1" ((g%8*32768+l.val*256+i.2.1.val)/256%128*2048+(g%8*32768+l.val*256+i.2.1.val)/32768%8*256+(g%8*32768+l.val*256+i.2.1.val)%256)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply zero_result (projectionRest rest)
  intro l
  dsimp only
  rw [a l,b l]
  exact CandidateValueWeights.product _


private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : AxesCandidate63 128 256 t
  observed : MemoryAs t "candidate_vbmm_3" (g * 32768) (fun _ => bf plus16)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_3" → t.mem r i = s.mem r i

attribute [local irreducible] prepareCandidate63 workCandidate63 in
theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_25" 131072 (fun i => bf (CandidateValueWeights.word i)))
    (right : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16))
    (readLeft : 131072 ≤ b "candidate_vto_copy_25") (readRight : 524288 ≤ b "candidate_vbmm_1")
    (write : 262144 ≤ b "candidate_vbmm_3") :
    ∃ t, Trace (projectionModel rest) b ((local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 346).take 4) s t ∧
      MemoryAs t "candidate_vbmm_3" 262144 (fun _ => bf plus16) := by
  let a := prepareCandidate63 rest 128 256 s
  have setup : Trace (projectionModel rest) b (startCandidate63 128 256) s a.val :=
    ⟨a.property, safePrepareCandidate63 rest 128 256 s b⟩
  have same : a.val.mem = s.mem := by unfold a prepareCandidate63; rfl
  have ready : Progress s 0 a.val := by
    refine ⟨preparedCandidate63 rest 128 256 s, ?_, fun r i _ => congrFun (congrFun same r) i⟩
    intro i live
    omega
  have advance (g : Nat) (p : State Word) (live : g < 8) (known : Progress s g p) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate63 128 256) (p.setReg "r67_group" .nat [] (fun _ => g)) t ∧
        Progress s (g + 1) t := by
    let t := workCandidate63 rest 128 256 p g known.axes
    have wrote : Trace (projectionModel rest) b (bodyCandidate63 128 256)
        (p.setReg "r67_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, safeWorkCandidate63 rest 128 256 p g known.axes b
        (by decide) (by decide) live readLeft readRight write⟩
    have priorLeft : MemoryAs p "candidate_vto_copy_25" 131072 (fun i => bf (CandidateValueWeights.word i)) :=
      fun i inside => (known.frame "candidate_vto_copy_25" i (by decide)).trans (left i inside)
    have priorRight : MemoryAs p "candidate_vbmm_1" 524288 (fun _ => bf plus16) :=
      fun i inside => (known.frame "candidate_vbmm_1" i (by decide)).trans (right i inside)
    refine ⟨t.val, wrote, stableAxesCandidate63 rest 128 256 p g known.axes, ?_, ?_⟩
    · intro i inside
      by_cases earlier : i < g * 32768
      · have off (j : TileIndex [128, 256]) : i ≠ outputAddressCandidate63 g j := by
          unfold outputAddressCandidate63
          omega
        exact (outputFrameCandidate63 rest p g known.axes "candidate_vbmm_3" i (Or.inr off)).trans
          (known.observed i earlier)
      · let j : TileIndex [128, 256] :=
          (⟨(i - g * 32768) / 256, by omega⟩, ⟨i % 256, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
        have loc : outputAddressCandidate63 g j = i := by
          dsimp [outputAddressCandidate63, j]
          omega
        rw [← loc]
        exact product_at rest 128 256 p g known.axes (by decide) (by decide) priorLeft priorRight j live
    · intro r i outside
      exact (outputFrameCandidate63 rest p g known.axes r i (Or.inl outside)).trans
        (known.frame r i outside)
  obtain ⟨t, work, result⟩ := indexed_loop (projectionModel rest) b "r67_group" 8
    (bodyCandidate63 128 256) (Progress s) a.val ready advance
  rw [← widthCandidate63_exact, splitCandidate63]
  exact ⟨t, setup.concat work, result.observed⟩

#axiomsClean product_at
#axiomsClean execute

end First

namespace Second

private theorem product_at (rest : Algebra Word)  (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate74 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤256)
    (left : MemoryAs s "candidate_vto_copy_29" 131072 (fun i => bf (CandidateValueWeights.word i))) (right : MemoryAs s "candidate_vbmm_1" 524288 (fun _=>bf plus16))
     (i : TileIndex [rows,cols]) (groupFit : g<8) :
    (workCandidate74 rest  rows cols s g axes).val.mem "candidate_vbmm_5" (outputAddressCandidate74 g i)=bf plus16 := by
  simp only [workCandidate74]
  erw [State.scatter_readback "candidate_vbmm_5" (outputAddressCandidate74 g) _ _ i (outputInjectiveCandidate74 rows cols g colsFit)]
  try dsimp only

  have a (l : Fin 128) :
      (s.mem "candidate_vto_copy_29" ((g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128)).read .bf16=store16 (CandidateValueWeights.word (g * 16384 + i.1.val * 128 + l.val)) := by
    have lFit := l.isLt
    have loc : (g%8*16384+i.1.val*128+l.val)/16384%8*16384+(g%8*16384+i.1.val*128+l.val)/128%128*128+(g%8*16384+i.1.val*128+l.val)%128= g * 16384 + i.1.val * 128 + l.val := by
      have rowFit := i.1.isLt
      omega
    rw [loc, left _ (by have rowFit := i.1.isLt; omega), read_bf]
  have b (l : Fin 128) :
      (s.mem "candidate_vbmm_1" ((g%8*32768+l.val*256+i.2.1.val)/256%128*2048+(g%8*32768+l.val*256+i.2.1.val)/32768%8*256+(g%8*32768+l.val*256+i.2.1.val)%256+262144)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply zero_result (projectionRest rest)
  intro l
  dsimp only
  rw [a l,b l]
  exact CandidateValueWeights.product _


private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : AxesCandidate74 128 256 t
  observed : MemoryAs t "candidate_vbmm_5" (g * 32768) (fun _ => bf plus16)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_5" → t.mem r i = s.mem r i

attribute [local irreducible] prepareCandidate74 workCandidate74 in
theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_29" 131072 (fun i => bf (CandidateValueWeights.word i)))
    (right : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16))
    (readLeft : 131072 ≤ b "candidate_vto_copy_29") (readRight : 524288 ≤ b "candidate_vbmm_1")
    (write : 262144 ≤ b "candidate_vbmm_5") :
    ∃ t, Trace (projectionModel rest) b ((local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 412).take 4) s t ∧
      MemoryAs t "candidate_vbmm_5" 262144 (fun _ => bf plus16) := by
  let a := prepareCandidate74 rest 128 256 s
  have setup : Trace (projectionModel rest) b (startCandidate74 128 256) s a.val :=
    ⟨a.property, safePrepareCandidate74 rest 128 256 s b⟩
  have same : a.val.mem = s.mem := by unfold a prepareCandidate74; rfl
  have ready : Progress s 0 a.val := by
    refine ⟨preparedCandidate74 rest 128 256 s, ?_, fun r i _ => congrFun (congrFun same r) i⟩
    intro i live
    omega
  have advance (g : Nat) (p : State Word) (live : g < 8) (known : Progress s g p) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate74 128 256) (p.setReg "r80_group" .nat [] (fun _ => g)) t ∧
        Progress s (g + 1) t := by
    let t := workCandidate74 rest 128 256 p g known.axes
    have wrote : Trace (projectionModel rest) b (bodyCandidate74 128 256)
        (p.setReg "r80_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, safeWorkCandidate74 rest 128 256 p g known.axes b
        (by decide) (by decide) live readLeft readRight write⟩
    have priorLeft : MemoryAs p "candidate_vto_copy_29" 131072 (fun i => bf (CandidateValueWeights.word i)) :=
      fun i inside => (known.frame "candidate_vto_copy_29" i (by decide)).trans (left i inside)
    have priorRight : MemoryAs p "candidate_vbmm_1" 524288 (fun _ => bf plus16) :=
      fun i inside => (known.frame "candidate_vbmm_1" i (by decide)).trans (right i inside)
    refine ⟨t.val, wrote, stableAxesCandidate74 rest 128 256 p g known.axes, ?_, ?_⟩
    · intro i inside
      by_cases earlier : i < g * 32768
      · have off (j : TileIndex [128, 256]) : i ≠ outputAddressCandidate74 g j := by
          unfold outputAddressCandidate74
          omega
        exact (outputFrameCandidate74 rest p g known.axes "candidate_vbmm_5" i (Or.inr off)).trans
          (known.observed i earlier)
      · let j : TileIndex [128, 256] :=
          (⟨(i - g * 32768) / 256, by omega⟩, ⟨i % 256, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
        have loc : outputAddressCandidate74 g j = i := by
          dsimp [outputAddressCandidate74, j]
          omega
        rw [← loc]
        exact product_at rest 128 256 p g known.axes (by decide) (by decide) priorLeft priorRight j live
    · intro r i outside
      exact (outputFrameCandidate74 rest p g known.axes r i (Or.inl outside)).trans
        (known.frame r i outside)
  obtain ⟨t, work, result⟩ := indexed_loop (projectionModel rest) b "r80_group" 8
    (bodyCandidate74 128 256) (Progress s) a.val ready advance
  rw [← widthCandidate74_exact, splitCandidate74]
  exact ⟨t, setup.concat work, result.observed⟩

#axiomsClean product_at
#axiomsClean execute

end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateValueProducts
