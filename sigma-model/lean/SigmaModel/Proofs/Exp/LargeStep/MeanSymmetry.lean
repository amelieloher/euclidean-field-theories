module

public import SigmaModel.Defs.Obs.Tangent

/-!
# Reindexing the tangent mean (Margins, L1390–L1394)
-/

public section

namespace SigmaModel.Margins

theorem tangentMean_turn {ι ι' ρ ρ' : Type} [Fintype ι] [Fintype ι']
    [Fintype ρ] [Fintype ρ'] {n : ℕ}
    (e : ι ≃ ι') (r : ρ ≃ ρ') (D : Matrix ρ ι ℝ) (D' : Matrix ρ' ι' ℝ)
    (C : Matrix ι ι ℝ) (C' : Matrix ι' ι' ℝ) (T : ι → Sph n) (T' : ι' → Sph n)
    (F : ρ → Amb n) (F' : ρ' → Amb n) (sgn : ρ → ℝ)
    (hD : ∀ x y, D' (r x) (e y) = sgn x * D x y)
    (hC : ∀ x y, C' (e x) (e y) = C x y)
    (hT : ∀ x, T' (e x) = T x) (hF : ∀ x, F' (r x) = sgn x • F x)
    (hs : ∀ x, sgn x * sgn x = 1) (x : ι) :
    tangentMean D' C' T' F' (e x) = tangentMean D C T F x := by
  unfold tangentMean
  rw [hT]
  apply congrArg (fun v => -tang (T x : Amb n) v)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  change C' (e x) (e y) • tang (T' (e y) : Amb n) (∑ z, D' z (e y) • F' z) = _
  rw [hC,hT]
  apply congrArg (fun v => C x y • tang (T y : Amb n) v)
  rw [← r.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  rw [hD,hF,smul_smul,show sgn z * D z y * sgn z = (sgn z * sgn z) * D z y by ring,
    hs,one_mul]

end SigmaModel.Margins
