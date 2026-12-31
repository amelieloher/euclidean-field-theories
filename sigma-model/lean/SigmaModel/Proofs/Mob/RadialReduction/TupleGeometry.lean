module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupBudget
public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceTranslation

/-! L5192–L5231. Cell translations of the original tuple at every level. -/

public section

namespace SigmaModel.MobRadialReduction

open scoped Matrix

/-- Dilation from one descendant level to the common final cell. -/
@[expose] def tupleShift (φ : ℝ → ℝ) (L j u : ℕ) (x : Lattice) : Lattice :=
  (ordinaryGrid φ (L^(j-u))).mat *ᵥ x

theorem tupleShift_succ {φ : ℝ → ℝ} {L j u : ℕ} (hu : u < j) (x : Lattice) :
    (ordinaryGrid φ L).mat *ᵥ tupleShift φ L j (u+1) x = tupleShift φ L j u x := by
  funext v
  simp only [tupleShift,DriftSchur.ordinaryMat_apply]
  rw [show j-u = (j-(u+1))+1 by omega,pow_succ,Nat.cast_mul]
  ring

theorem tupleShift_terminal (φ : ℝ → ℝ) (L j : ℕ) (x : Lattice) :
    tupleShift φ L j j x = x := by
  funext v
  simp [tupleShift,DriftSchur.ordinaryMat_apply]

/-- The ancestor of a point in the base final cell lies in the corresponding
base cell at each earlier level. -/
theorem ancestor_in_base_cell {φ : ℝ → ℝ} {L j u : ℕ} (hL : 0 < L) (hu : u ≤ j)
    {x : Lattice} (hx : x ∈ spinDescendants (L^j) 0 none) :
    ancestor (fun _ => ordinaryGrid φ L) 0 x u ∈ spinWindow 0 (L^(j-u)) := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc]
  intro v
  rw [SpinMeanProof.ancestor_coord φ hL 0 u _ v]
  simp only [Pi.zero_apply,mul_zero,zero_add]
  have hpos : (0:ℤ) < (L^u:ℕ) := by exact_mod_cast pow_pos hL u
  have hle : ((a v:ℕ):ℤ) < (L^j:ℕ) := by exact_mod_cast (a v).isLt
  have hd : (L^j:ℤ) = (L^u:ℤ)*(L^(j-u):ℤ) := by
    rw [← pow_add,Nat.add_sub_of_le hu]
  have hn : (0:ℤ) ≤ (a v:ℕ) := by positivity
  have he : ((a v:ℕ):ℤ)/(L^u:ℕ) < (L^(j-u):ℕ) := by
    apply (Int.ediv_lt_iff_lt_mul hpos).mpr
    push_cast at *
    rw [mul_comm,← hd]
    exact hle
  have he₀ : 0 ≤ ((a v:ℕ):ℤ)/(L^u:ℕ) := Int.ediv_nonneg hn hpos.le
  push_cast at he he₀ ⊢
  constructor <;> omega

/-- A common lifted envelope is sufficient to inject every enlarged support
into the fine period at any translated group. -/
theorem tuple_envelope_injective {φ : ℝ → ℝ} {L k j u R : ℕ} (hL : 0 < L)
    {X : TorusChain} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) k)
    (huj : u ≤ j) (hjk : j ≤ k) (hgap : 2*(L^(j-u)+R) < L^(k-u))
    (S : Finset Lattice) (hS : S ⊆ spinWindow 0 (L^(j-u)+R)) (z : Lattice) :
    Set.InjOn (fun y => (X.per u).proj (z+y)) S := by
  intro x hx y hy h
  have h' : (X.per u).proj x = (X.per u).proj y := by
    simpa only [map_add,add_left_cancel_iff] using h
  exact window_projection_injective hL hX (huj.trans hjk) hgap 0 (hS hx) (hS hy) h'

end SigmaModel.MobRadialReduction
