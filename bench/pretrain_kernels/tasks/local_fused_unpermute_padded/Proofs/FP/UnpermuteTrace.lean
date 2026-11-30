import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.SixTopValues
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Witness

namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.AdmittedInput
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedUnpermutePair
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open FPWitness (bounds)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 address widthOriginal0 widthOriginal1
  runOriginal0 runOriginal1 safeOriginal0 safeOriginal1 readOriginal0 readOriginal1 widthOriginal0_exact
  widthOriginal1_exact executeRank1 scatter2Execution RouteWeights Activations prepareCode
  widthCandidate5_exact widthCandidate6_exact narrowWidths)
open VeriTile.Triton.FP.PermuteProbabilityPair.SharedRoutes (RouteCaps setupCode routeCode weightsCode)

noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 31000

attribute [local irreducible] runOriginal0 runOriginal1 in
private theorem originalAtInput (rest : Algebra Word) (n : Nat) (positive : 0<n) (b : RegionName→Nat)
    (source : 524288≤b "input0") (scratch : 524288≤b "vto_copy_1") (scratchWrite : n≤b "vto_copy_1")
    (output : n≤b "out") :
    ∃ out, Trace (model rest) b ((widthOriginal0 n).surfaceBody ++ (widthOriginal1 n).surfaceBody) state out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  let first := runOriginal0 rest n state
  let last := runOriginal1 rest n first.val
  let selected : Fin n := ⟨0,positive⟩
  have offset : address 256 2048 selected.val=0 := by simp [address,selected]
  have left : Trace (model rest) b (widthOriginal0 n).surfaceBody state first.val :=
    ⟨first.property,safeOriginal0 rest n state b source scratchWrite⟩
  have right : Trace (model rest) b (widthOriginal1 n).surfaceBody first.val last.val :=
    ⟨last.property,safeOriginal1 rest n first.val b scratch output⟩
  have middle : (first.val.mem "vto_copy_1" (address 256 2048 selected.val)).read .bf16=store16 minus16 := by
    rw [offset]
    exact FP.PermuteProbabilityPair.SharedRoutes.cell_bf16 (readOriginal0 rest n state selected (by rfl))
  have final : last.val.mem "out" 0=Cell.mk .bf16 (store16 minus16) :=
    readOriginal1 rest n first.val selected (store16 minus16) middle
  exact ⟨last.val,left.concat right,final⟩


theorem original_on_input (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.Kernels.original.surfaceBody state t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  simpa only [original_source,widthOriginal0_exact,widthOriginal1_exact] using
    originalAtInput rest 524288 (by decide) b c.input0 c.original_copy c.original_copy c.out


theorem routes (rest : Algebra Word) (b : RegionName→Nat) (c : RouteCaps b) :
    ∃ out, Trace (model rest) b routeCode state out ∧
      (∀ i, (out.mem "candidate_vtopk_value" i).read .real=store32 zero32) ∧
      (∀ i, (out.mem "input0" i).read .real=negativeInput) := by
  have score : SixRanks.Scores state := by
    intro row e he
    change FP.PaddedRoutes.parameterWord 5 214 (row*128+e)=_
    exact SixRanks.readWord _ _ he
  have initial (i : Nat) : (state.mem "candidate_vtopk_value" i).read .real=store32 zero32 := rfl
  obtain ⟨s0,t0,computed,f0⟩ := SixRanks.execute_scores rest state b c.scores c.topValues score initial
  obtain ⟨s1,t1,f1⟩ := executeRank1 rest s0 b c.scores c.topIndices
  obtain ⟨s2,t2,f2⟩ := scatter2Execution rest s1 b c.topIndices c.route
  refine ⟨s2,t0.concat (t1.concat t2),?_,?_⟩
  · intro i
    rw [f2 "candidate_vtopk_value" i (Or.inl (by decide)),f1 "candidate_vtopk_value" i (Or.inl (by decide))]
    exact computed i
  · intro i
    rw [f2 "input0" i (Or.inl (by decide)),f1 "input0" i (Or.inl (by decide)),f0 "input0" i (by decide)]
    rfl


theorem setup (rest : Algebra Word) (b : RegionName→Nat) (c : RouteCaps b) :
    ∃ out, Trace (model rest) b setupCode state out ∧ RouteWeights out ∧
      Activations out "candidate_vto_copy_1" := by
  obtain ⟨first,h0,score,raw⟩ := routes rest b c
  obtain ⟨second,h1,weights,source⟩ := FP.PermuteProbabilityPair.SharedRoutes.prepare_weights rest b c first score raw
  have third : ∃ out, Trace (model rest) b prepareCode second out ∧ RouteWeights out ∧ Activations out "candidate_vto_copy_1" := by
    simpa only [prepareCode, ←widthCandidate5_exact, ←widthCandidate6_exact, RouteWeights, Activations] using
      narrowWidths rest b 32768 524288 c.routeWeights c.narrowed c.source c.cast second weights source
  obtain ⟨out,h2,w,x⟩ := third
  exact ⟨out,h0.concat (h1.concat h2),w,x⟩


attribute [local irreducible] ComputeKernel.surfaceBody in
theorem candidate_on_input (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.Kernels.candidate.surfaceBody state t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨s0,t0,w0,p0⟩ := setup rest b (routeCaps b c)
  obtain ⟨s1,t1,w1,p1⟩ := route_tokens rest b c s0 w0 p0
  obtain ⟨s2,t2,w2,p2⟩ := mask_tokens rest b c s1 w1 p1
  obtain ⟨s3,t3,w3,p3⟩ := scatter_tokens rest b c s2 w2 p2
  obtain ⟨s4,t4,w4,p4⟩ := filter_indices rest b c s3 w3 p3
  obtain ⟨s5,t5,p5,f5⟩ := projection27 rest b c s4 p4
  obtain ⟨s6,t6,p6,f6⟩ := projection28 rest b c s5 p5
  obtain ⟨s7,t7,p7,f7⟩ := projection29 rest b c s6 p6
  have w7 : RouteWeights s7 := by
    intro i
    rw [f7 "candidate_vto_copy" i.val (by decide),f6 "candidate_vto_copy" i.val (by decide),
        f5 "candidate_vto_copy" i.val (by decide)]
    exact w4 i
  obtain ⟨s8,t8,w8,f8⟩ := projection30 rest b c s7 w7
  have p8 : Masked s8 := by
    intro i
    rw [f8 "candidate_vwhere_4" i.val (by decide)]
    exact p7 i
  obtain ⟨s9,t9,p9,_⟩ := projection31 rest b c s8 p8 w8
  obtain ⟨s10,t10,p10,_⟩ := projection32 rest b c s9 p9
  obtain ⟨out,t11,checked⟩ := return_word rest b c s10 p10
  refine ⟨out,?_,checked⟩
  have trace := t0.concat (t1.concat (t2.concat (t3.concat (t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9.concat (t10.concat (t11)))))))))))
  simpa only [candidate_source,setupCode,routeCode,weightsCode,
    VeriTile.Triton.FP.PermuteProbabilityPair.prepareCode,routingCode,filterCode,returnCode,List.append_assoc] using trace


private theorem attach (kernel : ComputeKernel) (M : Algebra Word) (t : State Word)
    (initializes : (⟨kernel,M,[],Bool.false,fun _=>0,fun _=>Bool.true,none⟩ : Invocation Word).initial state=state)
    (trace : Trace M bounds kernel.surfaceBody state t) :
    ScheduleSafe bounds [{kernel:=kernel,backend:=M,pids:=fun _=>0}] state ∧
    runSchedule [{kernel:=kernel,backend:=M,pids:=fun _=>0}] state=some t := by
  exact ⟨by simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,initializes] using trace.safe,
    by simpa only [runSchedule_singleton,Invocation.run,FP.Structural.exec,initializes] using trace.ran⟩

theorem runs (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] state ∧
      ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] state ∧
      runSchedule [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] state=some left ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] state=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (store16 minus16) ∧
      right.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  have capacities : Caps bounds := by
    constructor <;> decide +kernel
  obtain ⟨left,done,outLeft⟩ := original_on_input rest bounds capacities
  obtain ⟨right,finished,outRight⟩ := candidate_on_input rest bounds capacities
  have l := attach Kernels.original (model rest) left (by rfl) done
  have r := attach Kernels.candidate (model rest) right (by rfl) finished
  exact ⟨left,right,l.1,r.1,l.2,r.2,outLeft,outRight⟩

#axiomsClean runs
end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.AdmittedInput
