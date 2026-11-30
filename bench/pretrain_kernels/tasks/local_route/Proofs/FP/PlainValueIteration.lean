import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainValueCut

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def plainValueRanging (d : Scratch) : List ComputeStmt :=
  plainValueRankStart d ++ [.forRangeDyn plainValueRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (plainValueRankLoop d)]

def plainValueSelecting (d : Scratch) : List ComputeStmt :=
  plainValueRanging d ++ (plainValueCutStart d ++
    [.forRangeDyn plainValueCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (plainValueCutLoop d)])

theorem plainValue_code (d : Scratch) : (plainSortedValue d).surfaceBody=plainValueSelecting d++plainValueCutTail d := by
  rw [plainValueRank_split,plainValueCut_split]
  simp only [plainValueSelecting,plainValueRanging,List.append_assoc]

theorem plainValue_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (plainValueRanging d) s t ∧
      RankReady plainValueRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := plainValueRankSetup M d s
  have ready : RankReady plainValueRanks d setup.val vals (computeRank eq lt vals 0) :=
    plainValueRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady plainValueRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (plainValueRankLoop d) (z.setReg plainValueRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (plainValueRankLoop d) (z.setReg plainValueRanks.other .nat [] (fun _=>cur)) ∧
        RankReady plainValueRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := plainValueRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,plainValueRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact plainValueRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d plainValueRanks (plainValueRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,plainValueRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem plainValue_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (plainValueSelecting d) s t ∧
      CutReady plainValueRanks plainValueCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := plainValue_ranks rest eq lt d s b bound vals read
  let setup := plainValueCutSetup M d ranked vals ranks rankReady
  have ready : CutReady plainValueRanks plainValueCuts setup.val chosen (computeCut chosen 0) :=
    plainValueCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady plainValueRanks plainValueCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (plainValueCutLoop d) (z.setReg plainValueCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (plainValueCutLoop d) (z.setReg plainValueCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady plainValueRanks plainValueCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := plainValueCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,plainValueCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact plainValueCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b plainValueRanks plainValueCuts (plainValueCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,plainValueCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((plainValueCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean plainValue_code
#axiomsClean plainValue_selects
end
end VeriTile.Triton.FP.RouterScratch
