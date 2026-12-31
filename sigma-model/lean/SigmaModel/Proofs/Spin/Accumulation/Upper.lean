module

public import SigmaModel.Proofs.Spin.Accumulation.Common
public import SigmaModel.Proofs.Spin.VarianceBelow.Above

/-! Upper range of `SpinVarianceAccumulation`, L3774–L3783. -/

public section

namespace SigmaModel.SpinAccumulation

noncomputable section

theorem quadratic_add (u : Lattice →₀ ℝ) (V E : Lattice → Lattice → ℝ) :
    spinQuadratic (fun x y => V x y + E x y) u = spinQuadratic V u + spinQuadratic E u := by
  simp only [spinQuadratic,Finsupp.sum,mul_add,Finset.sum_add_distrib]

theorem quadratic_scale (u : Lattice →₀ ℝ) (V : Lattice → Lattice → ℝ) (a : ℝ) :
    spinQuadratic (fun x y => a*V x y) u = a*spinQuadratic V u := by
  simp only [spinQuadratic,Finsupp.sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem quadratic_congr (u : Lattice →₀ ℝ) {V E : Lattice → Lattice → ℝ}
    (h : ∀ x ∈ u.support, ∀ y ∈ u.support, V x y = E x y) :
    spinQuadratic V u = spinQuadratic E u := by
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by simp only [h x hx y hy]

/-- Weight replacement in an error already of fourth order. -/
theorem upper_error {B K t δ η : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (u : Lattice →₀ ℝ) (w : Lattice → ℝ)
    (E : Lattice → Lattice → ℝ) (_hδ : 0 ≤ δ) (_hη : 0 ≤ η)
    (hw : ∀ x ∈ u.support, |w x| ≤ 2 ∧ |w x-t| ≤ K/B)
    (hE : ∀ x ∈ u.support, ∀ y ∈ u.support, |E x y| ≤ K/B^2)
    (hcommon : |spinQuadratic E u| ≤ K*mass u^2/B^2*(δ+η)) :
    |spinQuadratic (fun x y => w x*w y*E x y) u| ≤
      mass u^2/B^2*(K*(δ+η)+3*K^2/B) := by
  have hBpos : 0 < B := by linarith
  have hKpos : 0 < K := by linarith
  have hd (x y : Lattice) (hx : x ∈ u.support) (hy : y ∈ u.support) :
      |w x*w y-t^2| ≤ 3*K/B := by
    rw [show w x*w y-t^2 = (w x-t)*w y + t*(w y-t) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ht]
    have h1 := mul_le_mul (hw x hx).2 (hw y hy).1 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul ht' (hw y hy).2 (abs_nonneg _) zero_le_one
    exact (add_le_add h1 h2).trans_eq (by ring)
  have he : spinQuadratic (fun x y => w x*w y*E x y) u =
      t^2*spinQuadratic E u + spinQuadratic (fun x y => (w x*w y-t^2)*E x y) u := by
    rw [← quadratic_scale,← quadratic_add]
    exact quadratic_congr u (fun _ _ _ _ => by ring)
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
  have hh := quadratic_bound u (fun x y => (w x*w y-t^2)*E x y)
    (3*K^2/B^3) fun x hx y hy => by
      rw [abs_mul]
      exact (mul_le_mul (hd x y hx hy) (hE x hx y hy) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
  have ht2 : t^2 ≤ 1 := by nlinarith
  have h := mul_le_mul ht2 hcommon (abs_nonneg _) zero_le_one
  exact (add_le_add h hh).trans_eq (by ring)

/-- The leading common-centre covariance gains a power of the coalescence
bound in each unweighted factor. -/
theorem upper_leading {I : Type} [Fintype I] (u : Lattice →₀ ℝ)
    (C : I → I → ℝ) (p : Lattice → I → ℝ) (w : Lattice → ℝ)
    {B b K t δ J : ℝ} (hB : 1 ≤ B) (hb : B/4 ≤ b) (hK : 1 ≤ K)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hδ : 0 ≤ δ) (hJ : 0 ≤ J)
    (hzero : u.sum (fun _ a => a) = 0)
    (hC : ∀ x y, |C x y| ≤ K)
    (hrow : ∀ x ∈ u.support, ∑ v, |p x v| ≤ K)
    (hdiff : ∀ x ∈ u.support, ∑ v, |p x v-p 0 v| ≤ K*δ)
    (hw : ∀ x ∈ u.support, |w x-t| ≤ K/B)
    (hcoef : |t^2/b-1/B| ≤ K*J/B^2) :
    |spinQuadratic (fun x y => (w x*w y/b-1/B)*rowBilin C (p x) (p y)) u| ≤
      mass u^2/B^2 * (8*K^4*δ+4*K^5/B+K^4*J*δ^2) := by
  let P : I → ℝ := fun v => ∑ x ∈ u.support,u x*p x v
  let Q : I → ℝ := fun v => ∑ x ∈ u.support,u x*(w x-t)*p x v
  let V := fun x y => rowBilin C (p x) (p y)
  have hBp : 0 < B := by linarith
  have hbp : 0 < b := by linarith
  have hKp : 0 < K := by linarith
  have hmass := combined_row_mass u p t w K (K*δ) (K/B) hzero hKp.le
    (by positivity) (by positivity) hrow hdiff hw
  have hP : ∑ v, |P v| ≤ mass u*K*δ := hmass.1.trans_eq (by ring)
  have hQ : ∑ v, |Q v| ≤ mass u*K^2/B := hmass.2.trans_eq (by ring)
  have he : (fun v => ∑ x ∈ u.support,(u x*w x)*p x v) = t • P+Q := by
    funext v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,P,Q,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have he₀ : (fun v => ∑ x ∈ u.support,(u x*1)*p x v) = P := by
    simp [P]
  have hlead : spinQuadratic (fun x y => (w x*w y/b-1/B)*V x y) u =
      (t^2/b-1/B)*rowBilin C P P +
        (t/b)*rowBilin C P Q+(t/b)*rowBilin C Q P+(1/b)*rowBilin C Q Q := by
    have H : spinQuadratic (fun x y => (w x*w y/b-1/B)*V x y) u =
      (1/b)*spinQuadratic (fun x y => w x*w y*V x y) u +
        (-1/B)*spinQuadratic (fun x y => (1:ℝ)*1*V x y) u := by
      rw [← quadratic_scale,← quadratic_scale,← quadratic_add]
      exact quadratic_congr u (fun _ _ _ _ => by ring)
    rw [H]
    unfold V
    rw [quadratic_combined,quadratic_combined,he,he₀,rowBilin_add,
      rowBilin_scale,show rowBilin C (t • P) Q = rowBilin C (t • P) ((1:ℝ) • Q)
        from by rw [one_smul],rowBilin_scale,
      show rowBilin C Q (t • P) = rowBilin C ((1:ℝ) • Q) (t • P)
        from by rw [one_smul],rowBilin_scale,one_mul]
    ring
  change |spinQuadratic (fun x y => (w x*w y/b-1/B)*V x y) u| ≤ _
  rw [hlead]
  have hm := mass_nonneg u
  have hpq := (rowBilin_bound C P Q K hC).trans
    (by gcongr : _ ≤ K*(mass u*K*δ)*(mass u*K^2/B))
  have hqp := (rowBilin_bound C Q P K hC).trans
    (by gcongr : _ ≤ K*(mass u*K^2/B)*(mass u*K*δ))
  have hpp := (rowBilin_bound C P P K hC).trans
    (by gcongr : _ ≤ K*(mass u*K*δ)*(mass u*K*δ))
  have hqq := (rowBilin_bound C Q Q K hC).trans
    (by gcongr : _ ≤ K*(mass u*K^2/B)*(mass u*K^2/B))
  have hb' : 1/b ≤ 4/B := (div_le_div_iff₀ hbp hBp).2 (by linarith)
  have htB : |t/b| ≤ 4/B := by
    rw [abs_of_nonneg (div_nonneg ht hbp.le)]
    exact ((div_le_div_of_nonneg_right ht' hbp.le)).trans hb'
  have h₁ := mul_le_mul hcoef hpp (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul htB hpq (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul htB hqp (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul hb' hqq (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _ ) le_rfl |>.trans ?_)
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  simp only [abs_mul,abs_of_nonneg (one_div_nonneg.mpr hbp.le)]
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by ring)

end

end SigmaModel.SpinAccumulation
