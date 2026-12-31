module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.Griffiths.Interpolation
import Mathlib.Tactic.Ring

/-! The finite-volume Griffiths inequalities used at paper line 2748. The same
interpolation applies on the torus and in a box with zero exterior spins. -/

noncomputable section

open MeasureTheory MvPolynomial Filter
open scoped ENNReal NNReal

namespace Phi44.Proofs

open Griffiths

private def linearSpin {J V : Type*} [Fintype J] (p : J → MvPolynomial V ℝ≥0)
    (a : J → ℝ) (z : V → ℝ) : ℝ :=
  ∑ j, a j * evalPos z (p j)

private def linearPoly {J V : Type*} [Fintype J] (p : J → MvPolynomial V ℝ≥0)
    (a : J → ℝ) : MvPolynomial V ℝ≥0 :=
  ∑ j, C (a j).toNNReal * p j

private theorem eval_linearPoly {J V : Type*} [Fintype J] (p : J → MvPolynomial V ℝ≥0)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (z : V → ℝ) :
    evalPos z (linearPoly p a) = linearSpin p a z := by
  simp only [linearPoly, linearSpin, map_sum, map_mul, evalPos_C, Real.coe_toNNReal _ (ha _)]

private theorem linearSpin_affine {J V : Type*} [Fintype J] (p : J → MvPolynomial V ℝ≥0)
    (a b : J → ℝ) (t : ℝ) (z : V → ℝ) :
    linearSpin p (fun j => a j + t * b j) z = linearSpin p a z + t * linearSpin p b z := by
  simp only [linearSpin, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Finite geometry for the bond list and the coupling-independent part of its energy. -/
private structure SpinGeometry (A V : Type*) where
  site : V → A
  next : V → Fin 4 → A
  read : A → MvPolynomial V ℝ≥0
  diagonal : (V → ℝ) → ℝ
  even_diagonal : EvenEnergy diagonal

private def bondPoly {A V : Type*} (G : SpinGeometry A V) (b : V × Fin 4) :
    MvPolynomial V ℝ≥0 :=
  X b.1 * G.read (G.next b.1 b.2)

private def fields {A V : Type*} (G : SpinGeometry A V) (D : SiteData A) : V → ℝ :=
  fun i => D.field (G.site i)

private def bonds {A V : Type*} (G : SpinGeometry A V) (D : SiteData A) : V × Fin 4 → ℝ :=
  fun b => D.bond (G.site b.1) b.2

private def masses {A V : Type*} (G : SpinGeometry A V) (D : SiteData A) : V → ℝ :=
  fun i => D.mass (G.site i) / 2

private def squarePoly {V : Type*} (i : V) : MvPolynomial V ℝ≥0 := X i ^ 2

private def quartic {V : Type*} [Fintype V] (g : ℝ) (z : V → ℝ) : ℝ :=
  ∑ i, g / 4 * z i ^ 4

private def siteEnergy {A V : Type*} [Fintype V] (G : SpinGeometry A V) (g : ℝ)
    (D : SiteData A) (z : V → ℝ) : ℝ :=
  G.diagonal z + quartic g z + linearSpin squarePoly (masses G D) z

private theorem evenEnergy_scale_pow {V : Type*} (a : ℝ) {n : ℕ} (hn : Even n) (i : V) :
    EvenEnergy (fun z : V → ℝ => a * z i ^ n) :=
  EvenEnergy.coordinate (fun t => a * t ^ n) (continuous_const.mul (continuous_id.pow n))
    (fun t => by rw [hn.neg_pow]) i

private theorem even_siteEnergy {A V : Type*} [Fintype V]
    (G : SpinGeometry A V) (g : ℝ) (D : SiteData A) : EvenEnergy (siteEnergy G g D) := by
  have h4 : EvenEnergy (quartic (V := V) g) :=
    EvenEnergy.sum _ (fun i _ => evenEnergy_scale_pow _ (by decide : Even 4) i)
  apply (G.even_diagonal.add h4).add
  apply EvenEnergy.sum
  intro i _
  simpa only [squarePoly, map_pow, evalPos_X] using
    (evenEnergy_scale_pow (masses G D i) (by decide : Even 2) i)

private def exponent {A V : Type*} [Fintype V] (G : SpinGeometry A V) (g : ℝ)
    (D : SiteData A) (z : V → ℝ) : ℝ :=
  linearSpin X (fields G D) z + linearSpin (bondPoly G) (bonds G D) z - siteEnergy G g D z

private theorem continuous_linearSpin {J V : Type*} [Fintype J]
    (p : J → MvPolynomial V ℝ≥0) (a : J → ℝ) : Continuous (linearSpin p a) :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_evalPos (p j)))

private theorem exponent_continuous {A V : Type*} [Fintype V] (G : SpinGeometry A V)
    (g : ℝ) (D : SiteData A) : Continuous (exponent G g D) :=
  ((continuous_linearSpin X _).add (continuous_linearSpin (bondPoly G) _)).sub
    (even_siteEnergy G g D).continuous

private def interactionPoly {A V : Type*} [Fintype V]
    (G : SpinGeometry A V) (D : SiteData A) : MvPolynomial V ℝ≥0 :=
  linearPoly X (fields G D) + linearPoly (bondPoly G) (bonds G D)

private theorem eval_interactionPoly {A V : Type*} [Fintype V] (G : SpinGeometry A V)
    (D : SiteData A) (hf : ∀ x, 0 ≤ D.field x) (hb : ∀ x k, 0 ≤ D.bond x k) (z : V → ℝ) :
    evalPos z (interactionPoly G D) =
      linearSpin X (fields G D) z + linearSpin (bondPoly G) (bonds G D) z := by
  rw [interactionPoly, map_add,
    eval_linearPoly X (fields G D) (fun i => hf (G.site i)),
    eval_linearPoly (bondPoly G) (bonds G D) (fun b => hb (G.site b.1) b.2)]

private theorem exponent_eq {A V : Type*} [Fintype V] (G : SpinGeometry A V) (g : ℝ)
    (D : SiteData A) (hf : ∀ x, 0 ≤ D.field x) (hb : ∀ x k, 0 ≤ D.bond x k) :
    exponent G g D = fun z => evalPos z (interactionPoly G D) - siteEnergy G g D z := by
  funext z
  simp only [exponent, eval_interactionPoly G D hf hb]

private theorem finiteGriffiths {A V : Type*} [Fintype V] (G : SpinGeometry A V) (g : ℝ)
    (h : ∀ D : SiteData A, IsProbabilityMeasure (spinTilt (exponent G g D)) ∧
      ∀ (n : ℕ) (xs : Fin n → V), Integrable (fun z => ∏ i, z (xs i))
        (spinTilt (exponent G g D)))
    (D D' : SiteData A) (p : MvPolynomial V ℝ≥0)
    (hf : ∀ x, 0 ≤ D.field x) (hb : ∀ x k, 0 ≤ D.bond x k) :
    let mean := fun D => ∫ z, evalPos z p ∂spinTilt (exponent G g D)
    0 ≤ mean D ∧
      ((∀ x, D'.mass x = D.mass x) → (∀ x, D.field x ≤ D'.field x) →
        (∀ x k, D.bond x k ≤ D'.bond x k) → mean D ≤ mean D') ∧
      ((∀ x, D.mass x ≤ D'.mass x) → (∀ x, D'.field x = D.field x) →
        (∀ x k, D'.bond x k = D.bond x k) → mean D' ≤ mean D) := by
  have hi (D₀ : SiteData A) (r : MvPolynomial V ℝ≥0) :
      Integrable (fun z => evalPos z r) (spinTilt (exponent G g D₀)) :=
    integrable_evalPos (h D₀).2 r
  let q := interactionPoly G D
  have hq := exponent_eq G g D hf hb
  refine ⟨?_, ?_, ?_⟩
  · have hh := integral_eval_nonneg _ (even_siteEnergy G g D) p q
        (hq ▸ (h D).1) (hq ▸ hi D p)
    change 0 ≤ ∫ z, evalPos z p ∂spinTilt (exponent G g D)
    rw [hq]
    exact hh
  · intro hm hfield hbond
    let Δf := fun x => D'.field x - D.field x
    let Δb := fun x k => D'.bond x k - D.bond x k
    let δ : SiteData A := ⟨fun _ => 0, Δf, Δb⟩
    let d := interactionPoly G δ
    have hfd (x) : 0 ≤ δ.field x := sub_nonneg.mpr (hfield x)
    have hbd (x k) : 0 ≤ δ.bond x k := sub_nonneg.mpr (hbond x k)
    let path := fun t : ℝ => (⟨D.mass, fun x => D.field x + t * Δf x,
      fun x k => D.bond x k + t * Δb x k⟩ : SiteData A)
    have hpath (t : ℝ) : exponent G g (path t) =
        fun z => evalPos z q - siteEnergy G g D z + t * evalPos z d := by
      funext z
      change linearSpin X (fun i => fields G D i + t * fields G δ i) z +
        linearSpin (bondPoly G) (fun i => bonds G D i + t * bonds G δ i) z - siteEnergy G g D z = _
      simp only [linearSpin_affine, q, d, eval_interactionPoly G D hf hb,
        eval_interactionPoly G δ hfd hbd]
      ring
    have hend : path 1 = D' := by
      cases D'
      simp only [path, Δf, Δb, one_mul, add_sub_cancel, SiteData.mk.injEq]
      exact ⟨funext (fun x => (hm x).symm), True.intro, True.intro⟩
    have hh := integral_eval_le_along _ (even_siteEnergy G g D) q d p
      (fun t => hpath t ▸ (h (path t)).1) (fun t r => hpath t ▸ hi (path t) r)
    have h₁ : exponent G g D' = fun z => evalPos z q - siteEnergy G g D z + evalPos z d := by
      simpa only [hend, one_mul] using hpath 1
    change (∫ z, evalPos z p ∂spinTilt (exponent G g D)) ≤
      ∫ z, evalPos z p ∂spinTilt (exponent G g D')
    rw [hq, h₁]
    exact hh
  · intro hm hfield hbond
    have hf' x : 0 ≤ D'.field x := hfield x ▸ hf x
    have hb' x k : 0 ≤ D'.bond x k := hbond x k ▸ hb x k
    let q' := interactionPoly G D'
    have hq' := exponent_eq G g D' hf' hb'
    let Δm := fun x => D'.mass x - D.mass x
    let d := linearPoly squarePoly (fun i => Δm (G.site i) / 2)
    have hd (i : V) : 0 ≤ Δm (G.site i) / 2 :=
      div_nonneg (sub_nonneg.mpr (hm (G.site i))) (by norm_num)
    let path := fun t : ℝ => (⟨fun x => D'.mass x - t * Δm x, D'.field, D'.bond⟩ : SiteData A)
    have hpath (t : ℝ) : exponent G g (path t) =
        fun z => evalPos z q' - siteEnergy G g D' z + t * evalPos z d := by
      have hmasses : masses G (path t) = fun i => masses G D' i + (-t) * (Δm (G.site i) / 2) := by
        funext i
        simp only [masses, path]
        ring
      funext z
      change linearSpin X (fields G D') z + linearSpin (bondPoly G) (bonds G D') z -
        (G.diagonal z + quartic g z + linearSpin squarePoly (masses G (path t)) z) = _
      simp only [hmasses, linearSpin_affine, q', d,
        eval_interactionPoly G D' hf' hb', eval_linearPoly _ _ hd, siteEnergy]
      ring
    have hend : path 1 = D := by
      cases D
      simp only [path, Δm, one_mul, sub_sub_cancel, SiteData.mk.injEq]
      exact ⟨True.intro, funext hfield, funext fun x => funext (hbond x)⟩
    have hh := integral_eval_le_along _ (even_siteEnergy G g D') q' d p
      (fun t => hpath t ▸ (h (path t)).1) (fun t r => hpath t ▸ hi (path t) r)
    have h₁ : exponent G g D = fun z => evalPos z q' - siteEnergy G g D' z + evalPos z d := by
      simpa only [hend, one_mul] using hpath 1
    change (∫ z, evalPos z p ∂spinTilt (exponent G g D')) ≤
      ∫ z, evalPos z p ∂spinTilt (exponent G g D)
    rw [hq', h₁]
    exact hh

private theorem even_halfSquares {V : Type*} (i j : V) :
    EvenEnergy (fun z : V → ℝ => (z i ^ 2 + z j ^ 2) / 2) := by
  convert (evenEnergy_scale_pow (1 / 2) (by decide : Even 2) i).add
    (evenEnergy_scale_pow (1 / 2) (by decide : Even 2) j) using 1
  ext z
  ring

private def torusGeometry (N : ℕ) [NeZero N] : SpinGeometry (TorusSite N) (TorusSite N) where
  site := id
  next := fun x k => x + unitSite k
  read := X
  diagonal := fun z => ∑ x, ∑ k : Fin 4, (z (x + unitSite k) ^ 2 + z x ^ 2) / 2
  even_diagonal := EvenEnergy.sum _ fun x _ =>
    EvenEnergy.sum _ fun k _ => even_halfSquares (x + unitSite k) x

private theorem torus_exponent (N : ℕ) [NeZero N] (g : ℝ) (D : SiteData (TorusSite N)) :
    exponent (torusGeometry N) g D = fun z => -dataTorusEnergy N g D z := by
  funext z
  simp only [exponent, siteEnergy, quartic, linearSpin, fields, bonds, masses, bondPoly,
    torusGeometry, squarePoly, id_eq, dataTorusEnergy, Fintype.sum_prod_type, map_mul, map_pow,
    evalPos_X]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring_nf

private theorem torus_spinTilt (N : ℕ) [NeZero N] (g : ℝ) (D : SiteData (TorusSite N)) :
    spinTilt (exponent (torusGeometry N) g D) = dataTorusGibbs N g D := by
  rw [torus_exponent]
  rfl

private def boxRead (U : Finset Site) (x : Site) : MvPolynomial U ℝ≥0 :=
  if hx : x ∈ U then X ⟨x, hx⟩ else 0

private theorem eval_boxRead (U : Finset Site) (x : Site) (z : U → ℝ) :
    evalPos z (boxRead U x) = glue U z 0 x := by
  by_cases hx : x ∈ U
  · simp only [boxRead, glue, hx, dite_true, evalPos_X]
  · simp only [boxRead, glue, hx, dite_false, map_zero, Pi.zero_apply]

private theorem glue_at_mem (U : Finset Site) (z : U → ℝ) (x : U) : glue U z 0 x = z x := by
  rw [glue, dite_eq_left x.property]

private theorem even_boxHalfSquare (U : Finset Site) (x : Site) :
    EvenEnergy (fun z : U → ℝ => glue U z 0 x ^ 2 / 2) := by
  by_cases hx : x ∈ U
  · convert evenEnergy_scale_pow (1 / 2) (by decide : Even 2) (⟨x, hx⟩ : U) using 1
    ext z
    rw [glue_at_mem U z ⟨x, hx⟩]
    ring
  · simp only [glue, hx, dite_false, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact EvenEnergy.const 0

private def boxDiagonal (U : Finset Site) (z : U → ℝ) : ℝ :=
  ∑ x : U, ∑ k : Fin 4, ((glue U z 0 (x.1 + unitVec k) ^ 2 + z x ^ 2) / 2 +
    if x.1 - unitVec k ∈ U then 0 else z x ^ 2 / 2)

private theorem even_boxDiagonal (U : Finset Site) : EvenEnergy (boxDiagonal U) := by
  unfold boxDiagonal
  apply EvenEnergy.sum
  intro x _
  apply EvenEnergy.sum
  intro k _
  have hx : EvenEnergy (fun z => z x ^ 2 / 2) := by
    convert even_boxHalfSquare U x.1 using 1
    ext z
    rw [glue_at_mem U z x]
  have h₁ : EvenEnergy (fun z => (glue U z 0 (x.1 + unitVec k) ^ 2 + z x ^ 2) / 2) := by
    convert (even_boxHalfSquare U (x.1 + unitVec k)).add hx using 1
    ext z
    ring
  have h₂ : EvenEnergy (fun z => if x.1 - unitVec k ∈ U then 0 else z x ^ 2 / 2) := by
    split
    · exact EvenEnergy.const 0
    · exact hx
  exact h₁.add h₂

private def boxGeometry (U : Finset Site) : SpinGeometry Site U where
  site := Subtype.val
  next := fun x k => x.1 + unitVec k
  read := boxRead U
  diagonal := boxDiagonal U
  even_diagonal := even_boxDiagonal U

private theorem incoming_boundary_bond (U : Finset Site) (D : SiteData Site)
    (z : U → ℝ) (x : U) (k : Fin 4) :
    (if x.1 - unitVec k ∈ U then 0 else
        bondEnergy D (glue U z 0) (x.1 - unitVec k) k) =
      if x.1 - unitVec k ∈ U then 0 else z x ^ 2 / 2 := by
  by_cases hx : x.1 - unitVec k ∈ U
  · simp only [ite_eq_left hx]
  · have he : glue U z 0 (x.1 - unitVec k) = 0 := by
      simp only [glue, hx, dite_false, Pi.zero_apply]
    simp only [ite_eq_right hx, bondEnergy, sub_add_cancel, he, glue_at_mem U z x]
    ring

private theorem box_exponent (U : Finset Site) (g : ℝ) (D : SiteData Site) :
    exponent (boxGeometry U) g D = fun z => -dataLocalEnergy g D U (glue U z 0) := by
  funext z
  simp only [exponent, siteEnergy, quartic, linearSpin, fields, bonds, masses, bondPoly,
    boxGeometry, boxDiagonal, squarePoly, Fintype.sum_prod_type, map_mul, map_pow, evalPos_X,
    eval_boxRead, dataLocalEnergy]
  rw [← Finset.sum_coe_sort U]
  simp only [incoming_boundary_bond U D z]
  simp only [bondEnergy, glue_at_mem, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring_nf

private theorem box_spinTilt (g : ℝ) (U : Finset Site) (D : SiteData Site)
    (h : IsProbabilityMeasure (dataSpecification g D U 0)) :
    dataSpecification g D U 0 =
      (spinTilt (exponent (boxGeometry U) g D)).map (fun z => glue U z 0) := by
  let L := exponent (boxGeometry U) g D
  let w : (U → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (L z))
  let Z := ∫⁻ z, w z
  have hw : w = dataWeight g D U 0 := by
    dsimp only [w, L]
    rw [box_exponent]
    rfl
  have hm := measurable_glue U (0 : Field)
  have hspec : dataSpecification g D U 0 =
      Z⁻¹ • ((volume : Measure (U → ℝ)).withDensity w).map (fun z => glue U z 0) := by
    rw [dataSpecification, ← hw]
  have ht : Z ≠ ⊤ := by
    intro ht
    have hz : dataSpecification g D U 0 = 0 := by
      rw [hspec]
      rw [ht, ENNReal.inv_top, zero_smul]
    have hn : (0 : Measure Field) Set.univ = 1 := hz ▸ h.measure_univ
    exact zero_ne_one (show (0 : ℝ≥0∞) = 1 from hn)
  have hL : Continuous L := exponent_continuous _ _ _
  have hme : Measurable (fun z => Real.exp (L z)) := (Real.continuous_exp.comp hL).measurable
  have hi : Integrable (fun z => Real.exp (L z)) := ⟨hme.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.exp_nonneg _)).mpr
      (lt_top_iff_ne_top.mpr ht)⟩
  have hZ : ENNReal.ofReal (∫ z, Real.exp (L z)) = Z :=
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => Real.exp_nonneg _)
  have hZpos := integral_exp_pos hi
  have htilt : spinTilt L = Z⁻¹ • (volume : Measure (U → ℝ)).withDensity w := by
    rw [spinTilt, Measure.tilted, ← withDensity_smul _ hme.ennreal_ofReal]
    congr 1
    funext z
    rw [Pi.smul_apply, smul_eq_mul, ← hZ, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le),
      ENNReal.ofReal_inv_of_pos hZpos]
  rw [hspec, show exponent (boxGeometry U) g D = L from rfl, htilt,
    Measure.map_smul _ hm.aemeasurable]

private theorem box_moments (g : ℝ) (U : Finset Site) (D : SiteData Site)
    (h : IsProbabilityMeasure (dataSpecification g D U 0) ∧
      ∀ (n : ℕ) (xs : Fin n → Site),
        Integrable (fun φ : Field => ∏ i, φ (xs i)) (dataSpecification g D U 0)) :
    IsProbabilityMeasure (spinTilt (exponent (boxGeometry U) g D)) ∧
      ∀ (n : ℕ) (xs : Fin n → U),
        Integrable (fun z => ∏ i, z (xs i)) (spinTilt (exponent (boxGeometry U) g D)) := by
  have hm : AEMeasurable (fun z => glue U z 0) (spinTilt (exponent (boxGeometry U) g D)) :=
    (measurable_glue U 0).aemeasurable
  have hd := box_spinTilt g U D h.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).mp (hd ▸ h.1), ?_⟩
  intro n xs
  have hh := h.2 n (fun i => (xs i).1)
  have hmF : Measurable (fun φ : Field => ∏ i, φ (xs i).1) := by fun_prop
  rw [hd] at hh
  have hi := (integrable_map_measure hmF.aestronglyMeasurable hm).mp hh
  convert hi using 1
  funext z
  simp only [Function.comp_apply, glue_at_mem U]

private theorem box_integral (g : ℝ) (U : Finset Site) (D : SiteData Site)
    (h : IsProbabilityMeasure (dataSpecification g D U 0))
    (n : ℕ) (xs : Fin n → Site) :
    (∫ φ, ∏ i, φ (xs i) ∂dataSpecification g D U 0) =
      ∫ z, evalPos z (∏ i, boxRead U (xs i)) ∂spinTilt (exponent (boxGeometry U) g D) := by
  have hmF : Measurable (fun φ : Field => ∏ i, φ (xs i)) := by fun_prop
  rw [box_spinTilt g U D h, integral_map (measurable_glue U 0).aemeasurable
    hmF.aestronglyMeasurable]
  simp only [map_prod, eval_boxRead]

/-- Griffiths–Ginibre inequalities for the finite-volume Gibbs measures of line 2748. -/
public theorem griffithsGinibre_of (h : Phi44.DataGibbsIsProbability.Stmt) :
    Phi44.GriffithsGinibre.Stmt := by
  intro g hg
  constructor
  · intro N _ D D' n xs hf hb
    have ht (D₀ : SiteData (TorusSite N)) := (h g hg).2.1 N D₀
    have hm (D₀ : SiteData (TorusSite N)) :
        IsProbabilityMeasure (spinTilt (exponent (torusGeometry N) g D₀)) ∧
          ∀ (m : ℕ) (ys : Fin m → TorusSite N),
            Integrable (fun z => ∏ i, z (ys i)) (spinTilt (exponent (torusGeometry N) g D₀)) := by
      rw [torus_spinTilt]
      exact ht D₀
    simpa only [torus_spinTilt, evalPos_spinProduct] using
      finiteGriffiths (torusGeometry N) g hm D D' (spinProduct xs) hf hb
  · intro U D D' n xs hf hb
    have hm (D₀ : SiteData Site) := (h g hg).1 D₀ U 0
    rw [box_integral g U D (hm D).1 n xs, box_integral g U D' (hm D').1 n xs]
    exact finiteGriffiths (boxGeometry U) g
      (fun D₀ => box_moments g U D₀ (hm D₀)) D D' (∏ i, boxRead U (xs i)) hf hb

end Phi44.Proofs
