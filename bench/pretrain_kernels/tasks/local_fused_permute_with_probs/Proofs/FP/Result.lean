import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Proofs.FP.Prefix

namespace VeriTile.Triton.FP.FusedWeightedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

open VeriTile.Triton.FP.PermutePair (sample)
open VeriTile.Triton.FP.PermuteProbabilityPair (RouteWeights address_bound)
open VeriTile.Triton.FP.PermuteProbabilityPair.SharedRoutes (setupCode routeCode weightsCode run_route_prefix)
open VeriTile.Triton.FP.FusedPermutePair (stored_bf16 stored_real dataIndex_bound reduceAddress_bound)

def Gathered (t : State Word) : Prop :=
  ∀ i : Fin 67108864, (t.mem "candidate_vindex" i.val).read .bf16=store16 plus16

attribute [local irreducible] runCandidate23 in
theorem projection23At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vclamp_min") (src1 : 3147776≤b "candidate_vscatter_add") (cap : n≤b "candidate_vindex") (input : PositiveScatter s) :
    ∃ t, Trace (model rest) b (widthCandidate23 n).surfaceBody s t ∧
      (∀ i : Fin n, (t.mem "candidate_vindex" i.val).read .bf16=store16 plus16) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vindex" → t.mem r j=s.mem r j := by
  let t := runCandidate23 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate23 rest n s b src0 src1 cap⟩,?_,
    fun r j keep=>frameCandidate23 rest n s r j (Or.inl keep)⟩
  intro i
  exact stored_bf16 (readCandidate23 rest n s i (input ⟨_,scatterIndex_bound s i.val⟩))

theorem projection23 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : PositiveScatter s) :
    ∃ t, Trace (model rest) b stageCandidate23.surfaceBody s t ∧ Gathered t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vindex" → t.mem r j=s.mem r j := by
  simpa only [Gathered,widthCandidate23_exact] using
    projection23At rest b 67108864 s c.vclamp_min c.vscatter_add c.vindex input

def Widened (t : State Word) : Prop :=
  ∀ i : Fin 67108864, (t.mem "candidate_vto_copy_6" i.val).read .real=store32 zero32

attribute [local irreducible] runCandidate24 in
theorem projection24At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 67108864≤b "candidate_vindex") (cap : n≤b "candidate_vto_copy_6") (input : Gathered s) :
    ∃ t, Trace (model rest) b (widthCandidate24 n).surfaceBody s t ∧
      (∀ i : Fin n, (t.mem "candidate_vto_copy_6" i.val).read .real=store32 zero32) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_6" → t.mem r j=s.mem r j := by
  let t := runCandidate24 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate24 rest n s b src0 cap⟩,?_,
    fun r j keep=>frameCandidate24 rest n s r j (Or.inl keep)⟩
  intro i
  exact stored_real (readCandidate24 rest n s i (input ⟨_,dataIndex_bound i.val⟩))

theorem projection24 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : Gathered s) :
    ∃ t, Trace (model rest) b stageCandidate24.surfaceBody s t ∧ Widened t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_6" → t.mem r j=s.mem r j := by
  simpa only [Widened,widthCandidate24_exact] using
    projection24At rest b 67108864 s c.vindex c.vto_copy_6 input

def Masked (t : State Word) : Prop :=
  ∀ i : Fin 67108864, (t.mem "candidate_vwhere_4" i.val).read .real=store32 zero32

attribute [local irreducible] runCandidate25 in
theorem projection25At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vge") (src1 : 67108864≤b "candidate_vto_copy_6") (cap : n≤b "candidate_vwhere_4") (input : Widened s) :
    ∃ t, Trace (model rest) b (widthCandidate25 n).surfaceBody s t ∧
      (∀ i : Fin n, (t.mem "candidate_vwhere_4" i.val).read .real=store32 zero32) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere_4" → t.mem r j=s.mem r j := by
  let t := runCandidate25 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate25 rest n s b src0 src1 cap⟩,?_,
    fun r j keep=>frameCandidate25 rest n s r j (Or.inl keep)⟩
  intro i
  exact stored_real (readCandidate25 rest n s i (input ⟨_,dataIndex_bound i.val⟩))

theorem projection25 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : Widened s) :
    ∃ t, Trace (model rest) b stageCandidate25.surfaceBody s t ∧ Masked t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere_4" → t.mem r j=s.mem r j := by
  simpa only [Masked,widthCandidate25_exact] using
    projection25At rest b 67108864 s c.vge c.vto_copy_6 c.vwhere_4 input

def WidenedWeights (t : State Word) : Prop :=
  ∀ i : Fin 32768, WidenedWeight ((t.mem "candidate_vto_copy_7" i.val).read .real)

attribute [local irreducible] runCandidate26 in
theorem projection26At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy") (cap : n≤b "candidate_vto_copy_7") (input : RouteWeights s) :
    ∃ t, Trace (model rest) b (widthCandidate26 n).surfaceBody s t ∧
      (∀ i : Fin n, WidenedWeight ((t.mem "candidate_vto_copy_7" i.val).read .real)) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_7" → t.mem r j=s.mem r j := by
  let t := runCandidate26 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate26 rest n s b src0 cap⟩,?_,
    fun r j keep=>frameCandidate26 rest n s r j (Or.inl keep)⟩
  intro i
  exact readCandidate26 rest n s i (input ⟨_,address_bound 256 128 i.val (by decide) (by decide)⟩)

theorem projection26 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : RouteWeights s) :
    ∃ t, Trace (model rest) b stageCandidate26.surfaceBody s t ∧ WidenedWeights t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_7" → t.mem r j=s.mem r j := by
  simpa only [WidenedWeights,widthCandidate26_exact] using
    projection26At rest b 32768 s c.vto_copy c.vto_copy_7 input

def Weighted (t : State Word) : Prop :=
  ∀ i : Fin 67108864, (t.mem "candidate_vmul" i.val).read .real=store32 zero32

attribute [local irreducible] runCandidate27 in
theorem projection27At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 67108864≤b "candidate_vwhere_4") (src1 : 32768≤b "candidate_vto_copy_7") (cap : n≤b "candidate_vmul") (input : Masked s) (w : WidenedWeights s) :
    ∃ t, Trace (model rest) b (widthCandidate27 n).surfaceBody s t ∧
      (∀ i : Fin n, (t.mem "candidate_vmul" i.val).read .real=store32 zero32) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vmul" → t.mem r j=s.mem r j := by
  let t := runCandidate27 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate27 rest n s b src0 src1 cap⟩,?_,
    fun r j keep=>frameCandidate27 rest n s r j (Or.inl keep)⟩
  intro i
  exact stored_real (readCandidate27 rest n s i (input ⟨_,dataIndex_bound i.val⟩) (w ⟨_,weightIndex_bound i.val⟩))

theorem projection27 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : Masked s) (w : WidenedWeights s) :
    ∃ t, Trace (model rest) b stageCandidate27.surfaceBody s t ∧ Weighted t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vmul" → t.mem r j=s.mem r j := by
  simpa only [Weighted,widthCandidate27_exact] using
    projection27At rest b 67108864 s c.vwhere_4 c.vto_copy_7 c.vmul input w

def Reduced (t : State Word) : Prop :=
  ∀ i : Fin 524288, (t.mem "candidate_vsum_3" i.val).read .real=store32 zero32

attribute [local irreducible] runCandidate28 in
theorem projection28At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 67108864≤b "candidate_vmul") (cap : n≤b "candidate_vsum_3") (input : Weighted s) :
    ∃ t, Trace (model rest) b (widthCandidate28 n).surfaceBody s t ∧
      (∀ i : Fin n, (t.mem "candidate_vsum_3" i.val).read .real=store32 zero32) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsum_3" → t.mem r j=s.mem r j := by
  let t := runCandidate28 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate28 rest n s b src0 cap⟩,?_,
    fun r j keep=>frameCandidate28 rest n s r j (Or.inl keep)⟩
  intro i
  exact stored_real (readCandidate28 rest n s i (fun j=>input ⟨_,reduceAddress_bound i.val j.val j.isLt⟩))

theorem projection28 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : Weighted s) :
    ∃ t, Trace (model rest) b stageCandidate28.surfaceBody s t ∧ Reduced t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsum_3" → t.mem r j=s.mem r j := by
  simpa only [Reduced,widthCandidate28_exact] using
    projection28At rest b 524288 s c.vmul c.vsum_3 input

def returnCode : List ComputeStmt := stageCandidate29.surfaceBody ++ stageCandidate30.surfaceBody

attribute [local irreducible] runCandidate29 runCandidate30 in
theorem returnAt (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat) (positive : 0<n)
    (src : 524288≤b "candidate_vsum_3") (scratchRead : 524288≤b "candidate_vto_copy_8")
    (scratchWrite : n≤b "candidate_vto_copy_8") (dest : n≤b "out") (input : Reduced s) :
    ∃ t, Trace (model rest) b ((widthCandidate29 n).surfaceBody ++ (widthCandidate30 n).surfaceBody) s t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  let middle := runCandidate29 rest n s
  let out := runCandidate30 rest n middle.val
  let zero : Fin n := ⟨0,positive⟩
  have first : Trace (model rest) b (widthCandidate29 n).surfaceBody s middle.val :=
    ⟨middle.property,safeCandidate29 rest n s b src scratchWrite⟩
  have last : Trace (model rest) b (widthCandidate30 n).surfaceBody middle.val out.val :=
    ⟨out.property,safeCandidate30 rest n middle.val b scratchRead dest⟩
  have atZero : address 256 2048 zero.val=0 := by simp [address, zero]
  have origin : (s.mem "candidate_vsum_3" (address 256 2048 zero.val)).read .real=store32 zero32 := by
    rw [atZero]
    exact input ⟨0,by decide⟩
  have word : (middle.val.mem "candidate_vto_copy_8" (address 256 2048 zero.val)).read .bf16=store16 plus16 := by
    rw [atZero]
    exact stored_bf16 (readCandidate29 rest n s zero origin)
  exact ⟨out.val,first.concat last,readCandidate30 rest n middle.val zero word⟩

theorem return_word (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : Reduced s) :
    ∃ t, Trace (model rest) b returnCode s t ∧ t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  simpa only [returnCode,widthCandidate29_exact,widthCandidate30_exact] using
    returnAt rest b s 524288 (by decide) c.vsum_3 c.vto_copy_8 c.vto_copy_8 c.out input

attribute [local irreducible] ComputeKernel.surfaceBody in
theorem execute_candidate (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_permute_with_probs.Kernels.candidate.surfaceBody sample t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨s0,t0,w0,p0⟩ := run_route_prefix rest b (routeCaps b c)
  obtain ⟨s1,t1,w1,p1⟩ := route_tokens rest b c s0 w0 p0
  obtain ⟨s2,t2,w2,p2⟩ := mask_tokens rest b c s1 w1 p1
  obtain ⟨s3,t3,w3,p3⟩ := scatter_tokens rest b c s2 w2 p2
  obtain ⟨s4,t4,w4,p4⟩ := filter_indices rest b c s3 w3 p3
  obtain ⟨s5,t5,p5,f5⟩ := projection23 rest b c s4 p4
  obtain ⟨s6,t6,p6,f6⟩ := projection24 rest b c s5 p5
  obtain ⟨s7,t7,p7,f7⟩ := projection25 rest b c s6 p6
  have w7 : RouteWeights s7 := by
    intro i
    rw [f7 "candidate_vto_copy" i.val (by decide),f6 "candidate_vto_copy" i.val (by decide),
        f5 "candidate_vto_copy" i.val (by decide)]
    exact w4 i
  obtain ⟨s8,t8,w8,f8⟩ := projection26 rest b c s7 w7
  have p8 : Masked s8 := by
    intro i
    rw [f8 "candidate_vwhere_4" i.val (by decide)]
    exact p7 i
  obtain ⟨s9,t9,p9,_⟩ := projection27 rest b c s8 p8 w8
  obtain ⟨s10,t10,p10,_⟩ := projection28 rest b c s9 p9
  obtain ⟨out,t11,checked⟩ := return_word rest b c s10 p10
  refine ⟨out,?_,checked⟩
  have trace := t0.concat (t1.concat (t2.concat (t3.concat (t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9.concat (t10.concat (t11)))))))))))
  simpa only [candidate_source,setupCode,routeCode,weightsCode,
    VeriTile.Triton.FP.PermuteProbabilityPair.prepareCode,routingCode,filterCode,returnCode,List.append_assoc] using trace

#axiomsClean execute_candidate
end
end VeriTile.Triton.FP.FusedWeightedPair
