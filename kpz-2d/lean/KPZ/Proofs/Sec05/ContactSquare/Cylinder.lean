module

public import KPZ.Proofs.Sec05.ContactSquare.Coordinates
public import KPZ.Statements.Sec05.Background
import KPZ.Proofs.Sec05.ContactSquare.PlanarKernel
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The equation on a two-contact cylinder

A lifted end point of the planar Feynman–Kac kernel solves the two-contact
equation on the separated cylinder in Step 2 of the proof of Proposition 5.13.
-/

open Filter Laplacian
open scoped ENNReal Topology

namespace KPZ.ContactSquare

private theorem update_comp_add {n : ℕ} (X β : Fin n → Plane) (i : Fin n) (u : Plane) :
    Function.update (X + β) i (u + β i) = Function.update X i u + β := by
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

private theorem laplacian_shift (f : Plane → ℝ) (x v : Plane) :
    Δ (fun u => f (u + v)) x = Δ f (x + v) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_add_right]

private theorem potential_two_pairs {n : ℕ} {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) {X : Fin n → Plane} {a b c e : Fin n}
    (hab : a < b) (hce : c < e) (hac : a ≠ c)
    (h₁ : ‖X a - X b‖ + d / 4 < l.toReal)
    (h₂ : ‖X c - X e‖ + d / 4 < l.toReal)
    (hother : ∀ i j : Fin n, i < j → (i, j) ≠ (a, b) → (i, j) ≠ (c, e) →
      d / 4 < torusNorm l (X i - X j)) :
    pairSumPotential η d v l X =
      pairPotential η d v (X a - X b) + pairPotential η d v (X c - X e) := by
  classical
  have hw (z : Plane) (hz : d / 4 < ‖z‖) : pairPotential η d v z = 0 := by
    rw [pairPotential, resolvent_rescale_autocorr_vanishes η hd hz, mul_zero]
  let w := pairPotential η d v
  have hterm (i j : Fin n) (hij : i < j) :
      periodize l w (X i - X j) =
        (if i = a ∧ j = b then w (X a - X b) else 0) +
        (if i = c ∧ j = e then w (X c - X e) else 0) := by
    by_cases h : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h
      rw [periodize_eq_of_short_support hw h₁]
      simp [hac, w]
    · by_cases h' : i = c ∧ j = e
      · obtain ⟨rfl, rfl⟩ := h'
        rw [periodize_eq_of_short_support hw h₂]
        simp [hac.symm, w]
      · rw [periodize_vanishes_of_torusNorm hw (hother i j hij
          (fun he => h (Prod.mk.inj he)) (fun he => h' (Prod.mk.inj he)))]
        simp [h, h']
  have hs (i : Fin n) :
      (∑ j ∈ Finset.Ioi i, periodize l w (X i - X j)) =
        (if i = a then w (X a - X b) else 0) + (if i = c then w (X c - X e) else 0) := by
    rw [Finset.sum_congr rfl fun j hj => hterm i j (Finset.mem_Ioi.mp hj),
      Finset.sum_add_distrib]
    by_cases h : i = a
    · subst i
      simp [hac, hab]
    · by_cases h' : i = c
      · subst i
        simp [h, hce]
      · simp [h, h']
  unfold pairSumPotential
  change (∑ i, ∑ j ∈ Finset.Ioi i, periodize l w (X i - X j)) = _
  simp_rw [hs, Finset.sum_add_distrib]
  simp [w]

private theorem contactLaplacian_eq {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (f : (Fin n → Plane) → ℝ) (hf : ContDiff ℝ 2 f) (y : Fin (2 + m) → Plane)
    (z z' : Plane) :
    let X := contactPositions e y ![z, z']
    (∑ i, Δ (fun u => f (Function.update X i u)) (X i)) / 2 =
      (∑ j : Fin (2 + m), (if (j : ℕ) < 2 then (1 / 4 : ℝ) else 1 / 2) *
        Δ (fun u => f (contactPositions e (Function.update y j u) ![z, z'])) (y j)) +
      Δ (fun u => f (contactPositions e y ![u, z'])) z +
      Δ (fun u => f (contactPositions e y ![z, u])) z' := by
  intro X
  have h₀ (u : Plane) : Function.update ![z, z'] (0 : Fin 2) u = ![u, z'] := by
    ext j
    fin_cases j <;> simp
  have h₁ (u : Plane) : Function.update ![z, z'] (1 : Fin 2) u = ![z, u] := by
    ext j
    fin_cases j <;> simp
  have hc : ∀ j : Fin 2, ((Fin.castAdd m j : Fin (2 + m)) : ℕ) < 2 := fun j => j.isLt
  have hn : ∀ j : Fin m, ¬ ((Fin.natAdd 2 j : Fin (2 + m)) : ℕ) < 2 := by
    intro j
    simp only [Fin.val_natAdd]
    omega
  rw [contactPositions_diffusion e f hf y ![z, z'], Fin.sum_univ_add, Fin.sum_univ_two
    (f := fun j => Δ (fun u => f (contactPositions e y (Function.update ![z, z'] j u)))
      (![z, z'] j))]
  simp only [hc, hn, ite_eq_left, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
    h₀, h₁, add_assoc]

/-- The lifted density in coordinates with time zero at the top of the cylinder. -/
@[expose] public noncomputable def liftedContactKernel (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    {m n : ℕ} (e : ContactLabels m ≃ Fin n) (Z : Fin n → Plane) (β : Fin n → lattice l) (T : ℝ)
    (q : ℝ × (Fin (2 + m) → Plane) × Plane × Plane) : ℝ :=
  (feynmanKacKernel (pairSumPotential η d v l) 0 (q.1 + T) Z
    (contactPositions e q.2.1 ![q.2.2.1, q.2.2.2] + fun i => (β i : Plane))).toReal

/-- Pull a lifted kernel back to two-contact coordinates. The equation holds at each point
where the two differences are short and the other lifted pair potentials vanish. -/
public theorem lifted_contact_equation
    (hFK : Foundations.FeynmanKacRegularity.Stmt) {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤)
    {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (he₁ : e (.inl 0) < e (.inr (.inl 0))) (he₂ : e (.inl 1) < e (.inr (.inl 1)))
    (Z : Fin n → Plane) (β : Fin n → lattice l) (T : ℝ) :
    let G := liftedContactKernel η d v l e Z β T
    ContinuousOn G ({t : ℝ | 0 < t + T} ×ˢ Set.univ) ∧
    ∀ t, 0 < t + T →
      ContDiff ℝ 2 (fun p => G (t, p)) ∧
      ∀ p : (Fin (2 + m) → Plane) × Plane × Plane,
        ‖p.2.1‖ + d / 4 < l.toReal → ‖p.2.2‖ + d / 4 < l.toReal →
        (∀ i j : Fin n, i < j → (i, j) ≠ (e (.inl 0), e (.inr (.inl 0))) →
          (i, j) ≠ (e (.inl 1), e (.inr (.inl 1))) →
          d / 4 < torusNorm l (contactPositions e p.1 ![p.2.1, p.2.2] i -
            contactPositions e p.1 ![p.2.1, p.2.2] j)) →
        HasDerivAt (fun t' => G (t', p)) (contactOperator η d v 2 G t p) t := by
  let V := pairSumPotential η d v l (n := n)
  have hV := pairSumPotential_contDiff η hd hl n (v := v)
  have hper := pairSumPotential_periodic η d v l n
  obtain ⟨hc, hder⟩ := forward_kernel_of hFK V hV
    (periodic_iteratedFDeriv_bounded hl hlt hV hper)
  intro G
  let K := fun (t : ℝ) (X : Fin n → Plane) => (feynmanKacKernel V 0 t Z X).toReal
  let B : Fin n → Plane := fun i => β i
  let A (p : (Fin (2 + m) → Plane) × Plane × Plane) :=
    contactPositions e p.1 ![p.2.1, p.2.2] + B
  have hs : ContDiff ℝ 2 A := by
    have hh : ContDiff ℝ 2 (fun p : (Fin (2 + m) → Plane) × Plane × Plane =>
        (![p.2.1, p.2.2] : Fin 2 → Plane)) := by
      apply contDiff_pi.mpr
      intro i
      fin_cases i
      · exact contDiff_snd.fst
      · exact contDiff_snd.snd
    exact ((contactPositions_contDiff e).comp (contDiff_fst.prodMk hh)).add contDiff_const
  have he (t : ℝ) (p : (Fin (2 + m) → Plane) × Plane × Plane) : G (t, p) = K (t + T) (A p) :=
    rfl
  change ContinuousOn G _ ∧ _
  constructor
  · have hm : Continuous (fun q : ℝ × (Fin (2 + m) → Plane) × Plane × Plane =>
        (q.1 + T, Z, A q.2)) :=
      (continuous_fst.add continuous_const).prodMk
        (continuous_const.prodMk (hs.continuous.comp continuous_snd))
    have hh : Set.MapsTo (fun q : ℝ × (Fin (2 + m) → Plane) × Plane × Plane =>
        (q.1 + T, Z, A q.2)) ({t : ℝ | 0 < t + T} ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ) :=
      fun q hq => ⟨hq.1, Set.mem_univ _⟩
    exact (hc.comp hm.continuousOn hh).congr (fun q _ => he q.1 q.2)
  · intro t ht
    have hK : ContDiff ℝ 2 (K (t + T)) :=
      ((hder (t + T) ht Z 0).2.1.of_le (by simp))
    refine ⟨?_, fun p hp hp' hsep => ?_⟩
    · simp_rw [he]
      exact hK.comp hs
    let X := contactPositions e p.1 ![p.2.1, p.2.2]
    let f := fun Y : Fin n → Plane => K (t + T) (Y + B)
    have hF : ContDiff ℝ 2 f := hK.comp (contDiff_id.add contDiff_const)
    have h := (hder (t + T) ht Z (A p)).2.2.comp_add_const t T
    change HasDerivAt (fun u => G (u, p)) _ t at h
    convert h using 1
    have hL (i : Fin n) :
        Δ (fun u => K (t + T) (Function.update (A p) i u)) (A p i) =
          Δ (fun u => f (Function.update X i u)) (X i) := by
      change Δ (fun u => K (t + T) (Function.update (X + B) i u)) (X i + B i) = _
      rw [← laplacian_shift (fun u => K (t + T) (Function.update (X + B) i u)) (X i) (B i)]
      simp_rw [update_comp_add]
      rfl
    have hdiff (j : Fin 2) :
        X (e (.inl j)) - X (e (.inr (.inl j))) = ![p.2.1, p.2.2] j := by
      simp only [X, contactPositions, Equiv.symm_apply_apply]
      module
    have hpot := potential_two_pairs (η := η) (v := v) (l := l) hd (X := X) he₁ he₂ (by simp)
      (show ‖X (e (.inl 0)) - X (e (.inr (.inl 0)))‖ + d / 4 < l.toReal by rw [hdiff]; exact hp)
      (show ‖X (e (.inl 1)) - X (e (.inr (.inl 1)))‖ + d / 4 < l.toReal by rw [hdiff]; exact hp')
      hsep
    simp only [hdiff, Matrix.cons_val_zero, Matrix.cons_val_one] at hpot
    have hpB : V (A p) = V X := hper B (fun i => (β i).2) X
    change contactOperator η d v 2 G t p =
      (∑ i, Δ (fun u => K (t + T) (Function.update (A p) i u)) (A p i)) / 2 +
        V (A p) * K (t + T) (A p)
    change V X = _ at hpot
    simp_rw [hL, hpB]
    rw [contactLaplacian_eq e f hF p.1 p.2.1 p.2.2, hpot]
    rfl

end KPZ.ContactSquare
