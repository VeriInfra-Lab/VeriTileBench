import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateSource

namespace VeriTile.Triton.FP.HD256NonAbsorbScore

open VeriTile Triton
set_option maxRecDepth 22000

/-! Unchanged source stages reused by the HD256 execution proof. -/

theorem original0_shared :
    original0.surfaceBody = NonAbsorbWideScore.original0.surfaceBody := rfl

theorem original1_shared :
    original1.surfaceBody = NonAbsorbWideScore.original1.surfaceBody := rfl

theorem original2_shared :
    original2.surfaceBody = NonAbsorbWideScore.original2.surfaceBody := rfl

theorem original4_shared :
    original4.surfaceBody = NonAbsorbWideScore.original4.surfaceBody := rfl

theorem original5_shared :
    original5.surfaceBody = NonAbsorbWideScore.original5.surfaceBody := rfl

theorem original6_shared :
    original6.surfaceBody = NonAbsorbWideScore.original6.surfaceBody := rfl

theorem original9_shared :
    original9.surfaceBody = NonAbsorbWideScore.original9.surfaceBody := rfl

theorem original10_shared :
    original10.surfaceBody = NonAbsorbWideScore.original10.surfaceBody := rfl

theorem original12_shared :
    original12.surfaceBody = NonAbsorbWideScore.original12.surfaceBody := rfl

theorem original13_shared :
    original13.surfaceBody = NonAbsorbWideScore.original13.surfaceBody := rfl

theorem original16_shared :
    original16.surfaceBody = NonAbsorbWideScore.original16.surfaceBody := rfl

theorem original17_shared :
    original17.surfaceBody = NonAbsorbWideScore.original17.surfaceBody := rfl

theorem original18_shared :
    original18.surfaceBody = NonAbsorbWideScore.original18.surfaceBody := rfl

theorem original19_shared :
    original19.surfaceBody = NonAbsorbWideScore.original19.surfaceBody := rfl

theorem original20_shared :
    original20.surfaceBody = NonAbsorbWideScore.original20.surfaceBody := rfl

theorem original21_shared :
    original21.surfaceBody = NonAbsorbWideScore.original21.surfaceBody := rfl

theorem original22_shared :
    original22.surfaceBody = NonAbsorbWideScore.original22.surfaceBody := rfl

theorem original23_shared :
    original23.surfaceBody = NonAbsorbWideScore.original23.surfaceBody := rfl

theorem original24_shared :
    original24.surfaceBody = NonAbsorbWideScore.original24.surfaceBody := rfl

theorem original25_shared :
    original25.surfaceBody = NonAbsorbWideScore.original25.surfaceBody := rfl

theorem original26_shared :
    original26.surfaceBody = NonAbsorbWideScore.original26.surfaceBody := rfl

theorem original28_shared :
    original28.surfaceBody = NonAbsorbWideScore.original28.surfaceBody := rfl

theorem original29_shared :
    original29.surfaceBody = NonAbsorbWideScore.original29.surfaceBody := rfl

theorem original30_shared :
    original30.surfaceBody = NonAbsorbWideScore.original30.surfaceBody := rfl

theorem original31_shared :
    original31.surfaceBody = NonAbsorbWideScore.original31.surfaceBody := rfl

theorem original32_shared :
    original32.surfaceBody = NonAbsorbWideScore.original32.surfaceBody := rfl

theorem original33_shared :
    original33.surfaceBody = NonAbsorbWideScore.original33.surfaceBody := rfl

theorem original34_shared :
    original34.surfaceBody = NonAbsorbWideScore.original34.surfaceBody := rfl

theorem original35_shared :
    original35.surfaceBody = NonAbsorbWideScore.original35.surfaceBody := rfl

theorem original36_shared :
    original36.surfaceBody = NonAbsorbWideScore.original36.surfaceBody := rfl

theorem original40_shared :
    original40.surfaceBody = NonAbsorbWideScore.original40.surfaceBody := rfl

theorem original43_shared :
    original43.surfaceBody = NonAbsorbWideScore.original43.surfaceBody := rfl

theorem original44_shared :
    original44.surfaceBody = NonAbsorbWideScore.original44.surfaceBody := rfl

theorem original45_shared :
    original45.surfaceBody = NonAbsorbWideScore.original45.surfaceBody := rfl

theorem original46_shared :
    original46.surfaceBody = NonAbsorbWideScore.original46.surfaceBody := rfl

theorem original47_shared :
    original47.surfaceBody = NonAbsorbWideScore.original47.surfaceBody := rfl

theorem original48_shared :
    original48.surfaceBody = NonAbsorbWideScore.original48.surfaceBody := rfl

theorem original49_shared :
    original49.surfaceBody = NonAbsorbWideScore.original49.surfaceBody := rfl

theorem original50_shared :
    original50.surfaceBody = NonAbsorbWideScore.original50.surfaceBody := rfl

theorem original51_shared :
    original51.surfaceBody = NonAbsorbWideScore.original51.surfaceBody := rfl

theorem original56_shared :
    original56.surfaceBody = NonAbsorbWideScore.original56.surfaceBody := rfl

theorem original57_shared :
    original57.surfaceBody = NonAbsorbWideScore.original57.surfaceBody := rfl

theorem original58_shared :
    original58.surfaceBody = NonAbsorbWideScore.original58.surfaceBody := rfl

theorem original59_shared :
    original59.surfaceBody = NonAbsorbWideScore.original59.surfaceBody := rfl

theorem original62_shared :
    original62.surfaceBody = NonAbsorbWideScore.original62.surfaceBody := rfl

theorem candidate0_shared :
    candidate0.surfaceBody = NonAbsorbWideScore.candidate0.surfaceBody := rfl

theorem candidate1_shared :
    candidate1.surfaceBody = NonAbsorbWideScore.candidate1.surfaceBody := rfl

theorem candidate2_shared :
    candidate2.surfaceBody = NonAbsorbWideScore.candidate2.surfaceBody := rfl

theorem candidate4_shared :
    candidate4.surfaceBody = NonAbsorbWideScore.candidate4.surfaceBody := rfl

theorem candidate5_shared :
    candidate5.surfaceBody = NonAbsorbWideScore.candidate5.surfaceBody := rfl

theorem candidate6_shared :
    candidate6.surfaceBody = NonAbsorbWideScore.candidate6.surfaceBody := rfl

theorem candidate9_shared :
    candidate9.surfaceBody = NonAbsorbWideScore.candidate9.surfaceBody := rfl

theorem candidate10_shared :
    candidate10.surfaceBody = NonAbsorbWideScore.candidate10.surfaceBody := rfl

theorem candidate12_shared :
    candidate12.surfaceBody = NonAbsorbWideScore.candidate12.surfaceBody := rfl

theorem candidate13_shared :
    candidate13.surfaceBody = NonAbsorbWideScore.candidate13.surfaceBody := rfl

theorem candidate16_shared :
    candidate16.surfaceBody = NonAbsorbWideScore.candidate16.surfaceBody := rfl

theorem candidate17_shared :
    candidate17.surfaceBody = NonAbsorbWideScore.candidate17.surfaceBody := rfl

theorem candidate18_shared :
    candidate18.surfaceBody = NonAbsorbWideScore.candidate18.surfaceBody := rfl

theorem candidate19_shared :
    candidate19.surfaceBody = NonAbsorbWideScore.candidate19.surfaceBody := rfl

theorem candidate20_shared :
    candidate20.surfaceBody = NonAbsorbWideScore.candidate20.surfaceBody := rfl

theorem candidate21_shared :
    candidate21.surfaceBody = NonAbsorbWideScore.candidate21.surfaceBody := rfl

theorem candidate22_shared :
    candidate22.surfaceBody = NonAbsorbWideScore.candidate22.surfaceBody := rfl

theorem candidate23_shared :
    candidate23.surfaceBody = NonAbsorbWideScore.candidate23.surfaceBody := rfl

theorem candidate24_shared :
    candidate24.surfaceBody = NonAbsorbWideScore.candidate24.surfaceBody := rfl

theorem candidate26_shared :
    candidate26.surfaceBody = NonAbsorbWideScore.candidate26.surfaceBody := rfl

theorem candidate27_shared :
    candidate27.surfaceBody = NonAbsorbWideScore.candidate27.surfaceBody := rfl

theorem candidate28_shared :
    candidate28.surfaceBody = NonAbsorbWideScore.candidate28.surfaceBody := rfl

theorem candidate29_shared :
    candidate29.surfaceBody = NonAbsorbWideScore.candidate29.surfaceBody := rfl

theorem candidate30_shared :
    candidate30.surfaceBody = NonAbsorbWideScore.candidate30.surfaceBody := rfl

theorem candidate31_shared :
    candidate31.surfaceBody = NonAbsorbWideScore.candidate31.surfaceBody := rfl

theorem candidate32_shared :
    candidate32.surfaceBody = NonAbsorbWideScore.candidate32.surfaceBody := rfl

theorem candidate33_shared :
    candidate33.surfaceBody = NonAbsorbWideScore.candidate33.surfaceBody := rfl

theorem candidate34_shared :
    candidate34.surfaceBody = NonAbsorbWideScore.candidate34.surfaceBody := rfl

theorem candidate37_shared :
    candidate37.surfaceBody = NonAbsorbWideScore.candidate37.surfaceBody := rfl

theorem candidate40_shared :
    candidate40.surfaceBody = NonAbsorbWideScore.candidate40.surfaceBody := rfl

theorem candidate41_shared :
    candidate41.surfaceBody = NonAbsorbWideScore.candidate41.surfaceBody := rfl

theorem candidate42_shared :
    candidate42.surfaceBody = NonAbsorbWideScore.candidate42.surfaceBody := rfl

theorem candidate43_shared :
    candidate43.surfaceBody = NonAbsorbWideScore.candidate43.surfaceBody := rfl

theorem candidate44_shared :
    candidate44.surfaceBody = NonAbsorbWideScore.candidate44.surfaceBody := rfl

theorem candidate45_shared :
    candidate45.surfaceBody = NonAbsorbWideScore.candidate45.surfaceBody := rfl

theorem candidate46_shared :
    candidate46.surfaceBody = NonAbsorbWideScore.candidate46.surfaceBody := rfl

theorem candidate47_shared :
    candidate47.surfaceBody = NonAbsorbWideScore.candidate47.surfaceBody := rfl

theorem candidate48_shared :
    candidate48.surfaceBody = NonAbsorbWideScore.candidate48.surfaceBody := rfl

theorem candidate57_shared :
    candidate57.surfaceBody = NonAbsorbWideScore.candidate57.surfaceBody := rfl

theorem candidate58_shared :
    candidate58.surfaceBody = NonAbsorbWideScore.candidate58.surfaceBody := rfl

theorem candidate59_shared :
    candidate59.surfaceBody = NonAbsorbWideScore.candidate59.surfaceBody := rfl

theorem candidate60_shared :
    candidate60.surfaceBody = NonAbsorbWideScore.candidate60.surfaceBody := rfl

theorem candidate61_shared :
    candidate61.surfaceBody = NonAbsorbWideScore.candidate61.surfaceBody := rfl

theorem candidate62_shared :
    candidate62.surfaceBody = NonAbsorbWideScore.candidate62.surfaceBody := rfl

theorem candidate68_shared :
    candidate68.surfaceBody = NonAbsorbWideScore.candidate68.surfaceBody := rfl

theorem candidate69_shared :
    candidate69.surfaceBody = NonAbsorbWideScore.candidate69.surfaceBody := rfl

theorem candidate70_shared :
    candidate70.surfaceBody = NonAbsorbWideScore.candidate70.surfaceBody := rfl

theorem candidate71_shared :
    candidate71.surfaceBody = NonAbsorbWideScore.candidate71.surfaceBody := rfl

theorem candidate72_shared :
    candidate72.surfaceBody = NonAbsorbWideScore.candidate72.surfaceBody := rfl

theorem candidate73_shared :
    candidate73.surfaceBody = NonAbsorbWideScore.candidate73.surfaceBody := rfl

theorem candidate77_shared :
    candidate77.surfaceBody = NonAbsorbWideScore.candidate77.surfaceBody := rfl

end VeriTile.Triton.FP.HD256NonAbsorbScore
