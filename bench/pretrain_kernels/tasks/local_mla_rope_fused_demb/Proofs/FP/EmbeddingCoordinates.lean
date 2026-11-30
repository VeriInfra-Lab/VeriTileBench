import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientBinding
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section

def old4 (batch : Fin 2) (row : Fin 128) (lane : Fin 4) : Fin 1024 :=
  ⟨batch.val*512+row.val*4+lane.val, by have := batch.isLt; have := row.isLt; have := lane.isLt; omega⟩

def new4 (batch : Fin 2) (row : Fin 128) (lane : Fin 4) : Fin 1024 :=
  ⟨row.val*8+batch.val*4+lane.val, by have := batch.isLt; have := row.isLt; have := lane.isLt; omega⟩

def old8 (batch : Fin 2) (row : Fin 128) (lane : Fin 8) : Fin 2048 :=
  ⟨batch.val*1024+row.val*8+lane.val, by have := batch.isLt; have := row.isLt; have := lane.isLt; omega⟩

def new8 (batch : Fin 2) (row : Fin 128) (lane : Fin 8) : Fin 2048 :=
  ⟨row.val*16+batch.val*8+lane.val, by have := batch.isLt; have := row.isLt; have := lane.isLt; omega⟩

theorem old4_coordinates (b : Fin 2) (r : Fin 128) (i : Fin 4) :
    (old4 b r i).val/512%2=b.val ∧ (old4 b r i).val/4%128=r.val ∧ (old4 b r i).val%4=i.val := by
  have hb := b.isLt
  have hr := r.isLt
  have hi := i.isLt
  simp only [old4,Fin.val_mk]
  omega

theorem new4_coordinates (b : Fin 2) (r : Fin 128) (i : Fin 4) :
    (new4 b r i).val/4%2=b.val ∧ (new4 b r i).val/8%128=r.val ∧ (new4 b r i).val%4=i.val := by
  have hb := b.isLt
  have hr := r.isLt
  have hi := i.isLt
  simp only [new4,Fin.val_mk]
  omega

theorem old8_coordinates (b : Fin 2) (r : Fin 128) (i : Fin 8) :
    (old8 b r i).val/1024%2=b.val ∧ (old8 b r i).val/8%128=r.val ∧ (old8 b r i).val%8=i.val := by
  have hb := b.isLt
  have hr := r.isLt
  have hi := i.isLt
  simp only [old8,Fin.val_mk]
  omega

theorem new8_coordinates (b : Fin 2) (r : Fin 128) (i : Fin 8) :
    (new8 b r i).val/8%2=b.val ∧ (new8 b r i).val/16%128=r.val ∧ (new8 b r i).val%8=i.val := by
  have hb := b.isLt
  have hr := r.isLt
  have hi := i.isLt
  simp only [new8,Fin.val_mk]
  omega

def low (lane : Fin 4) : Fin 8 := ⟨lane.val,by have := lane.isLt; omega⟩
def high (lane : Fin 4) : Fin 8 := ⟨lane.val+4,by have := lane.isLt; omega⟩

def Paired4 (old new : RegionName) (s t : State Word) : Prop :=
  ∀ b r i, s.mem old (old4 b r i).val=t.mem new (new4 b r i).val

def Paired8 (old new : RegionName) (s t : State Word) : Prop :=
  ∀ b r i, s.mem old (old8 b r i).val=t.mem new (new8 b r i).val

def Coefficients (old new : RegionName) (s t : State Word) : Prop :=
  ∀ (r : Fin 128) (i : Fin 4) (half : Fin 2),
    s.mem old (r.val*8+i.val)=t.mem new (r.val*8+i.val+half.val*4)

#axiomsClean old4_coordinates
#axiomsClean new4_coordinates
#axiomsClean old8_coordinates
#axiomsClean new8_coordinates
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
