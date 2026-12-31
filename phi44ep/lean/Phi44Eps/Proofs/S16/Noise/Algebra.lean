module

public import Mathlib.Analysis.Matrix.Order
import Phi44Eps.Proofs.S16.Laws.Matrices
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The algebra of the layers of the noise

Paper `paper/phi44eps.tex`, proof of Lemma 16.6, Steps 1 and 2 (lines 6413–6437). The matrices `D_{s,R}` on a torus commute. With `a = D_{s₀,s}`, `b = D_{s,s'}`, `c = D_{s',ρ}`, `e = D_{ρ,R}` all other matrices are sums
of these four and inverses of such sums. Here are the two identities for the noise (`noise_split`, `coeff_eq`) and the bounds of the three quadratic forms of Step 2, for commuting positive matrices `a`, `b`, `c`, `e`.
-/

public section

open scoped Matrix MatrixOrder

namespace Phi44Eps.Proofs.NoiseLayer

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

/-! ### Commuting matrices -/

/-- The four windows: commuting matrices with `a`, `b`, `e` positive definite and `c` positive semidefinite. -/
structure Windows (a b c e : Matrix X X ℝ) : Prop where
  ha : a.PosDef
  hb : b.PosDef
  hc : c.PosSemidef
  he : e.PosDef
  ab : Commute a b
  ac : Commute a c
  ae : Commute a e
  bc : Commute b c
  be : Commute b e
  ce : Commute c e

variable {a b c e : Matrix X X ℝ}

omit [DecidableEq X] in
private theorem Windows.comm (w : Windows a b c e) : ∀ A ∈ ({a, b, c, e} : Set (Matrix X X ℝ)), ∀ B ∈ ({a, b, c, e} : Set (Matrix X X ℝ)), A * B = B * A := by
  intro A hA B hB
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
  rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact w.ab.eq
      | exact w.ab.eq.symm
      | exact w.ac.eq
      | exact w.ac.eq.symm
      | exact w.ae.eq
      | exact w.ae.eq.symm
      | exact w.bc.eq
      | exact w.bc.eq.symm
      | exact w.be.eq
      | exact w.be.eq.symm
      | exact w.ce.eq
      | exact w.ce.eq.symm

/-- The windows and their inverses lie in a commutative algebra. -/
private theorem Windows.exists_algebra (w : Windows a b c e) :
    ∃ (𝒞 : Type u) (_ : CommRing 𝒞) (_ : Algebra ℝ 𝒞) (φ : 𝒞 →ₐ[ℝ] Matrix X X ℝ) (a' b' c' e' : 𝒞), φ a' = a ∧ φ b' = b ∧ φ c' = c ∧ φ e' = e ∧
      ∀ A : 𝒞, IsUnit (φ A).det → ∃ B : 𝒞, φ B = (φ A)⁻¹ ∧ A * B = 1 := by
  let T : Set (Matrix X X ℝ) := {a, b, c, e}
  let S : Subalgebra ℝ (Matrix X X ℝ) := Subalgebra.centralizer ℝ (Set.centralizer T)
  have hT {A : Matrix X X ℝ} (h : A ∈ T) : A ∈ S := (Subalgebra.mem_centralizer_iff ℝ).2 fun B hB => (Set.mem_centralizer_iff.1 hB A h).symm
  have hS {A B : Matrix X X ℝ} (hA : A ∈ S) (hB : B ∈ S) : A * B = B * A :=
    (Subalgebra.mem_centralizer_iff ℝ).1 hB A (Set.mem_centralizer_iff.2 fun C hC => (Subalgebra.mem_centralizer_iff ℝ).1 hA C (Set.mem_centralizer_iff.2 fun D hD => w.comm D hD C hC))
  let instComm : CommRing S := { S.toRing with mul_comm := fun A B => Subtype.ext (hS A.2 B.2) }
  refine ⟨S, instComm, S.algebra, S.val, ⟨a, hT (by simp [T])⟩, ⟨b, hT (by simp [T])⟩, ⟨c, hT (by simp [T])⟩, ⟨e, hT (by simp [T])⟩, rfl, rfl, rfl, rfl, fun A hA => ?_⟩
  refine ⟨⟨(A : Matrix X X ℝ)⁻¹, (Subalgebra.mem_centralizer_iff ℝ).2 fun B hB => ?_⟩, rfl, Subtype.ext (Matrix.mul_nonsing_inv _ hA)⟩
  exact (ObsLaws.commute_inv hA ((Subalgebra.mem_centralizer_iff ℝ).1 A.2 B hB).symm).eq.symm

section Ring

variable {𝒞 : Type*} [CommRing 𝒞] [Algebra ℝ 𝒞] {φ : 𝒞 →ₐ[ℝ] Matrix X X ℝ}

private theorem pos_mul {x y : 𝒞} (hx : (φ x).PosSemidef) (hy : (φ y).PosSemidef) : (φ (x * y)).PosSemidef := by
  rw [map_mul]
  exact ObsLaws.posSemidef_mul_of_commute hx hy (by rw [Commute, SemiconjBy, ← map_mul, mul_comm, map_mul])

private theorem pos_add {x y : 𝒞} (hx : (φ x).PosSemidef) (hy : (φ y).PosSemidef) : (φ (x + y)).PosSemidef := by
  rw [map_add]
  exact hx.add hy

private theorem pos_one : (φ 1).PosSemidef := by
  rw [map_one]
  exact Matrix.PosSemidef.one

private theorem pos_const {r : ℝ} (hr : 0 ≤ r) : (φ (algebraMap ℝ 𝒞 r)).PosSemidef := by
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  exact Matrix.PosSemidef.one.smul hr

private theorem symm_of_pos {x : 𝒞} (hx : (φ x).PosSemidef) : (φ x)ᵀ = φ x := by simpa using hx.isHermitian.eq

omit [DecidableEq X] in
private theorem form_le_of_pos {A B : Matrix X X ℝ} (h : (B - A).PosSemidef) (v : X → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  have h1 := h.dotProduct_mulVec_nonneg v
  rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h1

end Ring

/-! ### The noise -/

/-- **The noise in three parts** (lines 6410 and 6420). The three vectors on the right are `ζ_{ρ|s}`, `ζ_{s'|s}` and the noise of `h_s` for the base `(s',h_{s'})`. -/
theorem noise_split (w : Windows a b c e) (K H Q K' : X → ℝ) :
    ((a + b + c + e) * (a + b + c)⁻¹) *ᵥ (K - (e * (a + b + c + e)⁻¹) *ᵥ H) =
      ((a + b + c + e) * (a + b + c)⁻¹) *ᵥ (K - (e * (b + c + e)⁻¹) *ᵥ Q) + (e * (a + b + c)⁻¹ * a * b⁻¹) *ᵥ (K' - ((c + e) * (b + c + e)⁻¹) *ᵥ Q) +
        (e * (a + b + c)⁻¹ * (a + b) * b⁻¹) *ᵥ (Q - K' - (b * (a + b)⁻¹) *ᵥ (H - K')) := by
  have uT := ObsLaws.isUnit_det (((w.ha.add w.hb).add_posSemidef w.hc).add w.he)
  have uP := ObsLaws.isUnit_det ((w.ha.add w.hb).add_posSemidef w.hc)
  have uS := ObsLaws.isUnit_det (w.ha.add w.hb)
  have uTs := ObsLaws.isUnit_det ((w.hb.add_posSemidef w.hc).add w.he)
  have ub := ObsLaws.isUnit_det w.hb
  obtain ⟨𝒞, _, _, φ, a', b', c', e', rfl, rfl, rfl, rfl, hinv⟩ := w.exists_algebra
  simp only [← map_add] at uT uP uS uTs ⊢
  obtain ⟨t, ht, ht'⟩ := hinv _ uT
  obtain ⟨p, hp, hp'⟩ := hinv _ uP
  obtain ⟨q, hq, hq'⟩ := hinv _ uS
  obtain ⟨u, hu, hu'⟩ := hinv _ uTs
  obtain ⟨i, hi, hi'⟩ := hinv _ ub
  simp only [← ht, ← hp, ← hq, ← hu, ← hi, ← map_mul, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have e1 : (a' + b' + c' + e') * p * (e' * t) = e' * p * (a' + b') * i * (b' * q) := by linear_combination e' * p * ht' - e' * p * (a' + b') * q * hi' - e' * p * hq'
  have e2 : e' * p * a' * i + e' * p * (a' + b') * i * (b' * q) = e' * p * (a' + b') * i := by linear_combination e' * p * i * b' * hq' 
  have e3 : e' * p * (a' + b') * i = (a' + b' + c' + e') * p * (e' * u) + e' * p * a' * i * ((c' + e') * u) := by
    linear_combination (-(e' * p * (a' + b') * i)) * hu' + (e' * p * u * (a' + b' + c' + e')) * hi'
  have f1 : φ (e' * p * (a' + b') * i) *ᵥ Q = φ ((a' + b' + c' + e') * p * (e' * u)) *ᵥ Q + φ (e' * p * a' * i * ((c' + e') * u)) *ᵥ Q := by rw [← Matrix.add_mulVec, ← map_add, ← e3]
  have f2 : φ (e' * p * (a' + b') * i) *ᵥ K' = φ (e' * p * a' * i) *ᵥ K' + φ (e' * p * (a' + b') * i * (b' * q)) *ᵥ K' := by rw [← Matrix.add_mulVec, ← map_add, e2]
  rw [e1, f1, f2]
  abel

/-- `C'L = D_{ρ,R}Σ_ρ⁻¹Σ_s` (line 6417), and `L` is symmetric. -/
theorem coeff_eq (w : Windows a b c e) :
    (b * (1 - b * (a + b)⁻¹)) * (e * (a + b + c)⁻¹ * (a + b) * b⁻¹)ᵀ = e * (a + b + c)⁻¹ * a := by
  have hP := (w.ha.add w.hb).add_posSemidef w.hc
  have uP := ObsLaws.isUnit_det hP
  have uS := ObsLaws.isUnit_det (w.ha.add w.hb)
  have ub := ObsLaws.isUnit_det w.hb
  have hib := w.hb.inv.posSemidef
  have hiP := hP.inv.posSemidef
  have pe := w.he.posSemidef
  have pS := (w.ha.add w.hb).posSemidef
  obtain ⟨𝒞, _, _, φ, a', b', c', e', rfl, rfl, rfl, rfl, hinv⟩ := w.exists_algebra
  simp only [← map_add] at uP uS hiP pS ⊢
  obtain ⟨p, hp, hp'⟩ := hinv _ uP
  obtain ⟨q, hq, hq'⟩ := hinv _ uS
  obtain ⟨i, hi, hi'⟩ := hinv _ ub
  rw [← hp] at hiP
  rw [← hi] at hib
  rw [← hp, ← hq, ← hi, ← map_one φ]
  simp only [← map_mul, ← map_sub]
  rw [symm_of_pos (pos_mul (pos_mul (pos_mul pe hiP) pS) hib), ← map_mul]
  congr 1
  linear_combination (e' * p * (a' + b') * (1 - b' * q)) * hi' - e' * p * b' * hq'

/-! ### The three quadratic forms -/

/-- The first term of e.obs.Q (line 6426): `(Σ_RΣ_ρ⁻¹) cov(ζ_{ρ|s}) (Σ_RΣ_ρ⁻¹) ≤ 4 D_{ρ,R}`. -/
theorem form_first (w : Windows a b c e) (h : (a + b + c - e).PosSemidef) (v : X → ℝ) :
    v ⬝ᵥ ((((a + b + c + e) * (a + b + c)⁻¹) * (e * (1 - e * (b + c + e)⁻¹)) * ((a + b + c + e) * (a + b + c)⁻¹)ᵀ) *ᵥ v) ≤ 4 * (v ⬝ᵥ (e *ᵥ v)) := by
  have hP := (w.ha.add w.hb).add_posSemidef w.hc
  have hT := (hP.add w.he).posSemidef
  have hTs := (w.hb.add_posSemidef w.hc).add w.he
  have uP := ObsLaws.isUnit_det hP
  have uTs := ObsLaws.isUnit_det hTs
  have hiP := hP.inv.posSemidef
  have hiTs := hTs.inv.posSemidef
  have pe := w.he.posSemidef
  rw [← smul_eq_mul (4 : ℝ), ← dotProduct_smul, ← Matrix.smul_mulVec]
  refine form_le_of_pos ?_ v
  obtain ⟨𝒞, _, _, φ, a', b', c', e', rfl, rfl, rfl, rfl, hinv⟩ := w.exists_algebra
  simp only [← map_add, ← map_sub] at uP uTs hiP hT hiTs h ⊢
  obtain ⟨p, hp, hp'⟩ := hinv _ uP
  obtain ⟨u, hu, hu'⟩ := hinv _ uTs
  rw [← hp] at hiP
  rw [← hu] at hiTs
  rw [← hp, ← hu, ← map_one φ]
  simp only [← map_mul, ← map_sub, ← map_smul]
  have hA := pos_mul hT hiP
  rw [symm_of_pos hA, ← map_mul, ← map_sub]
  have e1 : (4 : ℝ) • e' - (a' + b' + c' + e') * p * (e' * (1 - e' * u)) * ((a' + b' + c' + e') * p) =
      e' * (a' + b' + c' - e') * p * (1 + 1 + 1 + e' * p) + (a' + b' + c' + e') * p * ((a' + b' + c' + e') * p) * (e' * (e' * u)) := by
    have h4 : (4 : ℝ) • e' = 4 * e' := by rw [Algebra.smul_def, map_ofNat]
    rw [h4]
    linear_combination (-(e' * (4 + (a' + b' + c') * p + 3 * e' * p))) * hp'
  rw [e1]
  exact pos_add (pos_mul (pos_mul (pos_mul pe h) hiP) (pos_add (pos_add (pos_add pos_one pos_one) pos_one) (pos_mul pe hiP))) (pos_mul (pos_mul hA hA) (pos_mul pe (pos_mul pe hiTs)))

/-- The term with `𝒮` (line 6432): its covariance is at most `D_{ρ,R}`. -/
theorem form_second (w : Windows a b c e) (h : (b - e).PosSemidef) (v : X → ℝ) :
    v ⬝ᵥ (((e * (a + b + c)⁻¹ * a * b⁻¹) * ((c + e) * (1 - (c + e) * (b + c + e)⁻¹)) * (e * (a + b + c)⁻¹ * a * b⁻¹)ᵀ) *ᵥ v) ≤ v ⬝ᵥ (e *ᵥ v) := by
  have hP := (w.ha.add w.hb).add_posSemidef w.hc
  have hTs := (w.hb.add_posSemidef w.hc).add w.he
  have uP := ObsLaws.isUnit_det hP
  have uTs := ObsLaws.isUnit_det hTs
  have ub := ObsLaws.isUnit_det w.hb
  have hiP := hP.inv.posSemidef
  have hiTs := hTs.inv.posSemidef
  have hib := w.hb.inv.posSemidef
  have pe := w.he.posSemidef
  have pa := w.ha.posSemidef
  have pb := w.hb.posSemidef
  have pbc := pb.add w.hc
  have pce := w.hc.add pe
  refine form_le_of_pos ?_ v
  obtain ⟨𝒞, _, _, φ, a', b', c', e', rfl, rfl, rfl, rfl, hinv⟩ := w.exists_algebra
  simp only [← map_add, ← map_sub] at uP uTs hiP hiTs pbc pce h ⊢
  obtain ⟨p, hp, hp'⟩ := hinv _ uP
  obtain ⟨u, hu, hu'⟩ := hinv _ uTs
  obtain ⟨i, hi, hi'⟩ := hinv _ ub
  rw [← hp] at hiP
  rw [← hu] at hiTs
  rw [← hi] at hib
  rw [← hp, ← hu, ← hi, ← map_one φ]
  simp only [← map_mul, ← map_sub]
  have hx := pos_mul pa hiP
  have hy := pos_mul pe hib
  rw [symm_of_pos (pos_mul (pos_mul (pos_mul pe hiP) pa) hib), ← map_mul, ← map_sub]
  have e1 : e' - e' * p * a' * i * ((c' + e') * (1 - (c' + e') * u)) * (e' * p * a' * i) =
      e' * ((b' + c') * p) + e' * (a' * p) * ((b' + c') * p) + e' * (a' * p) * (a' * p) * ((b' - e') * i) + e' * (a' * p) * (a' * p) * (e' * i) * (b' * u) := by
    have hz : 1 - (c' + e') * u = b' * u := by linear_combination -hu'
    have hx1 : (b' + c') * p = 1 - a' * p := by linear_combination hp'
    have hy1 : (b' - e') * i = 1 - e' * i := by linear_combination hi'
    have hz1 : b' * u = 1 - (c' + e') * u := hz.symm
    rw [hx1, hy1]
    linear_combination (-(e' * p * a' * i * (c' + e') * (e' * p * a' * i))) * hz + (-(e' * p * a' * (c' + e') * (e' * p * a' * i) * u)) * hi' - e' * (a' * p) * (a' * p) * (e' * i) * hz1
  rw [e1]
  exact pos_add (pos_add (pos_add (pos_mul pe (pos_mul pbc hiP)) (pos_mul (pos_mul pe hx) (pos_mul pbc hiP))) (pos_mul (pos_mul (pos_mul pe hx) hx) (pos_mul h hib)))
    (pos_mul (pos_mul (pos_mul (pos_mul pe hx) hx) hy) (pos_mul pb hiTs))

/-- `M = D_{ρ,R}Σ_ρ⁻¹Σ_s` is symmetric. -/
theorem deriv_symm (w : Windows a b c e) : (e * (a + b + c)⁻¹ * a)ᵀ = e * (a + b + c)⁻¹ * a := by
  have hP := (w.ha.add w.hb).add_posSemidef w.hc
  have uP := ObsLaws.isUnit_det hP
  have hiP := hP.inv.posSemidef
  have pe := w.he.posSemidef
  have pa := w.ha.posSemidef
  obtain ⟨𝒞, _, _, φ, a', b', c', e', rfl, rfl, rfl, rfl, hinv⟩ := w.exists_algebra
  simp only [← map_add] at uP hiP ⊢
  obtain ⟨p, hp, hp'⟩ := hinv _ uP
  rw [← hp] at hiP
  rw [← hp]
  simp only [← map_mul]
  exact symm_of_pos (pos_mul (pos_mul pe hiP) pa)

/-- The derivative term (line 6428), the part with `Σ_s⁻¹`. -/
theorem form_deriv (w : Windows a b c e) {l : ℝ} (hl : 0 ≤ l) (h : (l • (a + b + c) - e).PosSemidef) (v : X → ℝ) :
    ((e * (a + b + c)⁻¹ * a) *ᵥ v) ⬝ᵥ (a⁻¹ *ᵥ ((e * (a + b + c)⁻¹ * a) *ᵥ v)) ≤ l * (v ⬝ᵥ (e *ᵥ v)) := by
  have hs := deriv_symm w
  have hP := (w.ha.add w.hb).add_posSemidef w.hc
  have uP := ObsLaws.isUnit_det hP
  have ua := ObsLaws.isUnit_det w.ha
  have hiP := hP.inv.posSemidef
  have pe := w.he.posSemidef
  have pa := w.ha.posSemidef
  have pbc := w.hb.posSemidef.add w.hc
  have e0 : ((e * (a + b + c)⁻¹ * a) *ᵥ v) ⬝ᵥ (a⁻¹ *ᵥ ((e * (a + b + c)⁻¹ * a) *ᵥ v)) = v ⬝ᵥ (((e * (a + b + c)⁻¹ * a) * a⁻¹ * (e * (a + b + c)⁻¹ * a)) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, Matrix.mulVec_mulVec, dotProduct_comm]
    simp only [Matrix.mul_assoc]
  rw [e0, ← smul_eq_mul l, ← dotProduct_smul, ← Matrix.smul_mulVec]
  refine form_le_of_pos ?_ v
  obtain ⟨𝒞, _, _, φ, a', b', c', e', rfl, rfl, rfl, rfl, hinv⟩ := w.exists_algebra
  simp only [← map_add, ← map_smul, ← map_sub] at uP hiP pbc h ⊢
  obtain ⟨p, hp, hp'⟩ := hinv _ uP
  obtain ⟨j, hj, hj'⟩ := hinv _ ua
  rw [← hp] at hiP
  rw [← hp, ← hj]
  simp only [← map_mul, ← map_sub]
  have e1 : l • e' - e' * p * a' * j * (e' * p * a') = algebraMap ℝ 𝒞 l * e' * ((b' + c') * p) + e' * (a' * p) * ((l • (a' + b' + c') - e') * p) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    linear_combination (-(algebraMap ℝ 𝒞 l * e' * (1 + a' * p))) * hp' - e' * p * e' * p * a' * hj'
  rw [e1]
  exact pos_add (pos_mul (pos_mul (pos_const hl) pe) (pos_mul pbc hiP)) (pos_mul (pos_mul pe (pos_mul pa hiP)) (pos_mul h hiP))

/-- The derivative term (line 6428), the part with `G_s`. -/
theorem normSq_deriv (w : Windows a b c e) {δ : ℝ} (h : (δ • (1 : Matrix X X ℝ) - e).PosSemidef) (v : X → ℝ) :
    ((e * (a + b + c)⁻¹ * a) *ᵥ v) ⬝ᵥ ((e * (a + b + c)⁻¹ * a) *ᵥ v) ≤ δ * (v ⬝ᵥ (e *ᵥ v)) := by
  have hs := deriv_symm w
  have hP := (w.ha.add w.hb).add_posSemidef w.hc
  have uP := ObsLaws.isUnit_det hP
  have hiP := hP.inv.posSemidef
  have pe := w.he.posSemidef
  have pa := w.ha.posSemidef
  have pbc := w.hb.posSemidef.add w.hc
  have e0 : ((e * (a + b + c)⁻¹ * a) *ᵥ v) ⬝ᵥ ((e * (a + b + c)⁻¹ * a) *ᵥ v) = v ⬝ᵥ (((e * (a + b + c)⁻¹ * a) * (e * (a + b + c)⁻¹ * a)) *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [e0, ← smul_eq_mul δ, ← dotProduct_smul, ← Matrix.smul_mulVec]
  refine form_le_of_pos ?_ v
  obtain ⟨𝒞, _, _, φ, a', b', c', e', rfl, rfl, rfl, rfl, hinv⟩ := w.exists_algebra
  rw [← map_one φ] at h
  simp only [← map_add, ← map_smul, ← map_sub] at uP hiP pbc h ⊢
  obtain ⟨p, hp, hp'⟩ := hinv _ uP
  rw [← hp] at hiP
  rw [← hp]
  simp only [← map_mul, ← map_sub]
  have e1 : δ • e' - e' * p * a' * (e' * p * a') = e' * (δ • (1 : 𝒞) - e') + e' * e' * ((b' + c') * p) * (1 + a' * p) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    linear_combination (-(e' * e' * (1 + a' * p))) * hp'
  rw [e1]
  exact pos_add (pos_mul pe h) (pos_mul (pos_mul (pos_mul pe pe) (pos_mul pbc hiP)) (pos_add pos_one (pos_mul pa hiP)))

end Phi44Eps.Proofs.NoiseLayer
