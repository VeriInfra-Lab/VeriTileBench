import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainIndexCut

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def plainIndexRanging (d : Scratch) : List ComputeStmt :=
  plainIndexRankStart d ++ [.forRangeDyn plainIndexRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (plainIndexRankLoop d)]

def plainIndexSelecting (d : Scratch) : List ComputeStmt :=
  plainIndexRanging d ++ (plainIndexCutStart d ++
    [.forRangeDyn plainIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (plainIndexCutLoop d)])

theorem plainIndex_code (d : Scratch) : (plainSortedIndex d).surfaceBody=plainIndexSelecting d++plainIndexCutTail d := by
  rw [plainIndexRank_split,plainIndexCut_split]
  simp only [plainIndexSelecting,plainIndexRanging,List.append_assoc]

theorem plainIndex_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (plainIndexRanging d) s t ∧
      RankReady plainIndexRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := plainIndexRankSetup M d s
  have ready : RankReady plainIndexRanks d setup.val vals (computeRank eq lt vals 0) :=
    plainIndexRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady plainIndexRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (plainIndexRankLoop d) (z.setReg plainIndexRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (plainIndexRankLoop d) (z.setReg plainIndexRanks.other .nat [] (fun _=>cur)) ∧
        RankReady plainIndexRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := plainIndexRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,plainIndexRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact plainIndexRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d plainIndexRanks (plainIndexRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,plainIndexRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem plainIndex_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (plainIndexSelecting d) s t ∧
      CutReady plainIndexRanks plainIndexCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := plainIndex_ranks rest eq lt d s b bound vals read
  let setup := plainIndexCutSetup M d ranked vals ranks rankReady
  have ready : CutReady plainIndexRanks plainIndexCuts setup.val chosen (computeCut chosen 0) :=
    plainIndexCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady plainIndexRanks plainIndexCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (plainIndexCutLoop d) (z.setReg plainIndexCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (plainIndexCutLoop d) (z.setReg plainIndexCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady plainIndexRanks plainIndexCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := plainIndexCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,plainIndexCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact plainIndexCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b plainIndexRanks plainIndexCuts (plainIndexCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,plainIndexCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((plainIndexCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean plainIndex_code
#axiomsClean plainIndex_selects
end
end VeriTile.Triton.FP.RouterScratch
