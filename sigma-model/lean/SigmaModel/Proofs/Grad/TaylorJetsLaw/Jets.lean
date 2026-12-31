module

public import SigmaModel.Proofs.Grad.CoordinateMoments.Proof
public import SigmaModel.Proofs.Stiff.RegularAgreement.Jets
public import SigmaModel.Proofs.Stiff.Convexity.RegularJets
public import SigmaModel.Proofs.Stiff.Taylor.Quartic

/-!
# GradTaylorJetsLaw: the jets of the remainder as functions of the coordinates

P2:L3135–3139. For one coarse field and frame: the jets are smooth in `z`, their derivative
along a line is a sum of jets of the next order with one more fine label, and a bound of the
jets of order `j+1` together with the bound of the jets of order `j` at `z = 0` gives a bound
of the jets of order `j` at every `z`.
-/

public section

namespace SigmaModel.GradTaylorJetsLaw

open Finset Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped Topology

variable {g : Grid} {d : ℕ}

/-- The direction in the joint variables belonging to one label of `conditionalJet`. -/
@[expose] def dir (a : g.X ⊕ g.Y) (v : Amb d × Amb (d+1)) :
    (g.Y → Amb (d+1)) × EuclidCoords g.X d :=
  match a with
  | .inl x => (0, fun c => if c.1 = x then v.1 c.2 else 0)
  | .inr Y => (Pi.single Y v.2, 0)

/-- The joint function differentiated by `conditionalJet`. -/
@[expose] noncomputable def joint (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d) : ℝ :=
  normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1

/-- The jet of the remainder, as in the statement. -/
@[expose] noncomputable def J (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) {j : ℕ} (I : Fin j → g.X ⊕ g.Y) (v : Fin j → Amb d × Amb (d+1))
    (z : EuclidCoords g.X d) : ℝ :=
  conditionalJet (conditionalRemainder D V E) V z I v

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}

theorem J_eq {j : ℕ} (I : Fin j → g.X ⊕ g.Y) (v : Fin j → Amb d × Amb (d+1))
    (z : EuclidCoords g.X d) :
    J D V E I v z = iteratedFDeriv ℝ j (joint D V E) (fun Y => (V Y : Amb (d+1)), z)
      (fun i => dir (I i) (v i)) := by
  unfold J conditionalJet
  congr 1

/-- The joint function is smooth at the base field and every `z`. -/
theorem joint_contDiffAt (h : GradCoordinateMoments.Field D V E) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (joint D V E) (fun Y => (V Y : Amb (d+1)), z) := by
  choose e he using fun x => (h.frame x).2.1
  have hE : E = fun x => ⇑(e x) := funext he
  subst hE
  let S : ConditionalConvexity.Setup g d :=
    { D := D
      V := V
      e := e
      predict_ne := h.predict
      perp := fun x u => (h.frame x).2.2 u
      tau_pos := h.tau_pos
      tau_lt := h.tau_lt
      smoothU := h.energy
      domain := fun z => ⟨fun x => ⟨D.q V (fun x => ⇑(e x)) z x,
          mem_sphere_zero_iff_norm.mpr (h.unit z x)⟩, fun _ => rfl,
        h.inside z _ (fun _ => rfl)⟩ }
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.outer (p.1, S.cutMap p.2)) (S.base, z) :=
    ContDiffAt.comp (g := S.outer)
      (f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => (p.1, S.cutMap p.2))
      (S.base, z) (S.outer_contDiffAt z)
      (contDiffAt_fst.prodMk (S.cutMap_contDiff.contDiffAt.comp _ contDiffAt_snd))
  exact hs.congr_of_eventuallyEq (S.remainder_eventually z)

theorem continuous_J (h : GradCoordinateMoments.Field D V E) {j : ℕ}
    (I : Fin j → g.X ⊕ g.Y) (v : Fin j → Amb d × Amb (d+1)) :
    Continuous (J D V E I v) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have h1 : ContinuousAt (iteratedFDeriv ℝ j (joint D V E))
      (fun Y => (V Y : Amb (d+1)), z) :=
    ((joint_contDiffAt h z).iteratedFDeriv_right (m := 0) (i := j)
      (by exact_mod_cast le_top (a := ((0 + j : ℕ) : ℕ∞)))).continuousAt
  have h2 : ContinuousAt (fun z => iteratedFDeriv ℝ j (joint D V E)
      (fun Y => (V Y : Amb (d+1)), z)) z :=
    h1.comp (f := fun z => (fun Y => (V Y : Amb (d+1)), z)) (continuousAt_const.prodMk
      continuousAt_id)
  have h3 := (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin j => (g.Y → Amb (d+1)) × EuclidCoords g.X d) ℝ
      (fun i => dir (I i) (v i))).continuous.continuousAt.comp h2
  refine h3.congr (Eventually.of_forall fun w => ?_)
  exact (J_eq I v w).symm

theorem dir_cons {j : ℕ} (a : g.X ⊕ g.Y) (u : Amb d × Amb (d+1)) (I : Fin j → g.X ⊕ g.Y)
    (v : Fin j → Amb d × Amb (d+1)) :
    (fun i => dir ((Fin.cons a I : Fin (j+1) → g.X ⊕ g.Y) i)
      ((Fin.cons u v : Fin (j+1) → Amb d × Amb (d+1)) i)) =
      Fin.cons (dir a u) (fun i => dir (I i) (v i)) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp

theorem sum_dir (h : EuclidCoords g.X d) :
    ((0 : g.Y → Amb (d+1)), h) = ∑ y : g.X, dir (.inl y) (euclidSite h y, 0) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact (sum_eq_zero fun y _ => rfl).symm
  · rw [Prod.snd_sum]
    funext c
    rw [Finset.sum_apply]
    change h c = ∑ y : g.X, if c.1 = y then h (y, c.2) else 0
    rw [sum_ite_eq univ c.1, ite_eq_left (mem_univ _)]

/-- Linearity of the first slot over a finite sum. -/
private theorem cons_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    (M : W [×(n+1)]→L[ℝ] ℝ) {ι : Type*} (s : Finset ι) (a : ι → W) (m : Fin n → W) :
    M (Fin.cons (∑ i ∈ s, a i) m) = ∑ i ∈ s, M (Fin.cons (a i) m) := by
  change M.curryLeft (∑ i ∈ s, a i) m = ∑ i ∈ s, M.curryLeft (a i) m
  rw [map_sum, _root_.sum_apply]

/-- Linearity of the first slot over scalars. -/
private theorem cons_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    (M : W [×(n+1)]→L[ℝ] ℝ) (c : ℝ) (a : W) (m : Fin n → W) :
    M (Fin.cons (c • a) m) = c * M (Fin.cons a m) := by
  change M.curryLeft (c • a) m = c * M.curryLeft a m
  rw [map_smul]
  rfl

/-- Differentiation in `z` adds a fine label. -/
theorem hasDerivAt_J (hf : GradCoordinateMoments.Field D V E) {j : ℕ}
    (I : Fin j → g.X ⊕ g.Y) (v : Fin j → Amb d × Amb (d+1)) (h : EuclidCoords g.X d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => J D V E I v (s • h))
      (∑ y : g.X, J D V E (Fin.cons (.inl y) I) (Fin.cons (euclidSite h y, 0) v) (t • h)) t := by
  have he (s : ℝ) : ((fun Y => (V Y : Amb (d+1)), 0) : (g.Y → Amb (d+1)) × EuclidCoords g.X d) +
      s • (0, h) = (fun Y => (V Y : Amb (d+1)), s • h) := by
    refine Prod.ext ?_ ?_ <;> simp
  have hl := RegularAgreement.hasDerivAt_iteratedFDeriv_line (f := joint D V E) (k := j)
    (fun Y => (V Y : Amb (d+1)), 0) (0, h) (fun i => dir (I i) (v i)) t
    (by
      rw [he]
      exact (joint_contDiffAt hf (t • h)).of_le
        (by exact_mod_cast le_top (a := ((j+1 : ℕ) : ℕ∞))))
  simp only [he] at hl
  have hfun : (fun s : ℝ => J D V E I v (s • h)) = fun s =>
      iteratedFDeriv ℝ j (joint D V E) (fun Y => (V Y : Amb (d+1)), s • h)
        (fun i => dir (I i) (v i)) := funext fun s => J_eq I v _
  rw [hfun]
  refine hl.congr_deriv ?_
  rw [sum_dir, cons_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [J_eq, dir_cons]

/-- A bound for unit directions in the new slot gives the bound for any fine vector. -/
theorem abs_J_cons_le {j : ℕ} (y : g.X) (I : Fin j → g.X ⊕ g.Y)
    (v : Fin j → Amb d × Amb (d+1)) (u : Amb d) (z : EuclidCoords g.X d) {B : ℝ}
    (h : ∀ n : Amb d, ‖n‖ ≤ 1 → |J D V E (Fin.cons (.inl y) I) (Fin.cons (n, 0) v) z| ≤ B) :
    |J D V E (Fin.cons (.inl y) I) (Fin.cons (u, 0) v) z| ≤ ‖u‖ * B := by
  set n : Amb d := ‖u‖⁻¹ • u with hn
  have hn1 : ‖n‖ ≤ 1 := by
    rw [hn, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hu : u = ‖u‖ • n := by
    rcases eq_or_ne u 0 with h0 | h0
    · simp [h0]
    · rw [hn, smul_inv_smul₀ (norm_ne_zero_iff.mpr h0)]
  have hd : dir (g := g) (.inl y) (u, (0 : Amb (d+1))) =
      ‖u‖ • dir (g := g) (.inl y) (n, (0 : Amb (d+1))) := by
    refine Prod.ext ?_ ?_
    · change (0 : g.Y → Amb (d+1)) = ‖u‖ • 0
      rw [smul_zero]
    · funext c
      change (if c.1 = y then u c.2 else 0) = ‖u‖ * (if c.1 = y then n c.2 else 0)
      split
      · conv_lhs => rw [hu]
        rfl
      · rw [mul_zero]
  have he : J D V E (Fin.cons (.inl y) I) (Fin.cons (u, 0) v) z =
      ‖u‖ * J D V E (Fin.cons (.inl y) I) (Fin.cons (n, 0) v) z := by
    rw [J_eq, J_eq, dir_cons, dir_cons, hd, cons_smul]
  rw [he, abs_mul, abs_norm]
  exact mul_le_mul_of_nonneg_left (h n hn1) (norm_nonneg _)

/-- The diameter does not drop when a label is added, and sees the new block. -/
theorem diameter_cons {j : ℕ} (y x : g.X) (I : Fin j → g.X ⊕ g.Y)
    (hI : ∃ i, I i = .inl x) :
    (Compact.diameter (blockLabel g ∘ I) : ℝ) ≤
        Compact.diameter (blockLabel g ∘ (Fin.cons (.inl y) I : Fin (j+1) → g.X ⊕ g.Y)) ∧
      (siteDist (g.index x) (g.index y) : ℝ) ≤
        Compact.diameter (blockLabel g ∘ (Fin.cons (.inl y) I : Fin (j+1) → g.X ⊕ g.Y)) := by
  obtain ⟨i, hi⟩ := hI
  have : Nonempty (Fin j) := ⟨i⟩
  set I' : Fin (j+1) → g.X ⊕ g.Y := Fin.cons (.inl y) I with hI'
  have hs (k : Fin j) : (blockLabel g ∘ I') k.succ = (blockLabel g ∘ I) k := by
    simp only [Function.comp_apply, hI', Fin.cons_succ]
  constructor
  · have h : Compact.diameter (blockLabel g ∘ I) ≤ Compact.diameter (blockLabel g ∘ I') := by
      refine ciSup_le fun a => ciSup_le fun b => ?_
      rw [← hs a, ← hs b]
      exact ConditionalTaylor.siteDist_le_diameter _ _ _
    exact_mod_cast h
  · have h := ConditionalTaylor.siteDist_le_diameter (blockLabel g ∘ I') i.succ 0
    have h0 : (blockLabel g ∘ I') 0 = g.index y := by
      simp only [Function.comp_apply, hI', Fin.cons_zero]
      rfl
    have h1 : (blockLabel g ∘ I') i.succ = g.index x := by
      rw [hs, Function.comp_apply, hi]
      rfl
    rw [h0, h1] at h
    exact_mod_cast h

/-- The local scale with the coordinates of all sites, centred at `x`. -/
@[expose] noncomputable def size (l κ : ℝ) (x : g.X) (z : EuclidCoords g.X d) : ℝ :=
  l + ∑ y : g.X, Real.exp (-κ * siteDist (g.index x) (g.index y)) * ‖euclidSite z y‖

theorem le_size (l κ : ℝ) (x : g.X) (z : EuclidCoords g.X d) : l ≤ size l κ x z :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))

theorem size_smul_le (l κ : ℝ) (x : g.X) (z : EuclidCoords g.X d) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : size l κ x (t • z) ≤ size l κ x z := by
  refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  have h : euclidSite (t • z) y = t • euclidSite z y := rfl
  rw [h, norm_smul, Real.norm_of_nonneg ht0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht1

/-- One step of the Taylor expansion: from order `j+1` at every `z` and order `j` at zero
to order `j` at every `z`, at half the decay. -/
theorem step (hf : GradCoordinateMoments.Field D V E) (x : g.X) {j m : ℕ} {K c κ l : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hl : 0 ≤ l) (hκ : κ ≤ c/2)
    (hnext : ∀ I : Fin (j+1) → g.X ⊕ g.Y, (∃ i, I i = .inl x) →
      ∀ v : Fin (j+1) → Amb d × Amb (d+1), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ z,
        |J D V E I v z| ≤
          K * Real.exp (-c * Compact.diameter (blockLabel g ∘ I)) * size l κ x z ^ m)
    (I : Fin j → g.X ⊕ g.Y) (hI : ∃ i, I i = .inl x) (v : Fin j → Amb d × Amb (d+1))
    (hv : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1)
    (h0 : |J D V E I v 0| ≤
      K * Real.exp (-(c/2) * Compact.diameter (blockLabel g ∘ I)) * l ^ (m+1))
    (z : EuclidCoords g.X d) :
    |J D V E I v z| ≤
      K * Real.exp (-(c/2) * Compact.diameter (blockLabel g ∘ I)) * size l κ x z ^ (m+1) := by
  set A := K * Real.exp (-(c/2) * Compact.diameter (blockLabel g ∘ I)) with hA
  set S := size l κ x z with hS
  have hlS : l ≤ S := le_size l κ x z
  have hS0 : 0 ≤ S := hl.trans hlS
  have hA0 : 0 ≤ A := mul_nonneg hK (Real.exp_nonneg _)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖∑ y : g.X, J D V E (Fin.cons (.inl y) I) (Fin.cons (euclidSite z y, 0) v) (t • z)‖ ≤
        A * S ^ m * (S - l) := by
    intro t ht
    have hsum : S - l = ∑ y : g.X,
        Real.exp (-κ * siteDist (g.index x) (g.index y)) * ‖euclidSite z y‖ := by
      rw [hS, size, add_sub_cancel_left]
    rw [hsum, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    have hI' : ∃ i, (Fin.cons (.inl y) I : Fin (j+1) → g.X ⊕ g.Y) i = .inl x := by
      obtain ⟨i, hi⟩ := hI
      exact ⟨i.succ, by rw [Fin.cons_succ, hi]⟩
    have hdec : Real.exp (-c * Compact.diameter
          (blockLabel g ∘ (Fin.cons (.inl y) I : Fin (j+1) → g.X ⊕ g.Y))) ≤
        Real.exp (-(c/2) * Compact.diameter (blockLabel g ∘ I)) *
          Real.exp (-κ * siteDist (g.index x) (g.index y)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      obtain ⟨h1, h2⟩ := diameter_cons y x I hI
      have h3 : κ * (siteDist (g.index x) (g.index y) : ℝ) ≤
          c/2 * siteDist (g.index x) (g.index y) :=
        mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c/2 by linarith)
      have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c/2 by linarith)
      linarith
    have hunit (n : Amb d) (hn : ‖n‖ ≤ 1) :
        |J D V E (Fin.cons (.inl y) I) (Fin.cons (n, 0) v) (t • z)| ≤
          A * Real.exp (-κ * siteDist (g.index x) (g.index y)) * S ^ m := by
      have hv' : ∀ i, ‖((Fin.cons (n, 0) v : Fin (j+1) → Amb d × Amb (d+1)) i).1‖ ≤ 1 ∧
          ‖((Fin.cons (n, 0) v : Fin (j+1) → Amb d × Amb (d+1)) i).2‖ ≤ 1 := by
        refine Fin.cases ?_ (fun k => ?_)
        · simp [hn]
        · simpa using hv k
      refine (hnext _ hI' _ hv' (t • z)).trans ?_
      refine mul_le_mul ?_ ?_ ?_ (mul_nonneg hA0 (Real.exp_nonneg _))
      · rw [hA, mul_assoc]
        exact mul_le_mul_of_nonneg_left hdec hK
      · exact pow_le_pow_left₀ (hl.trans (le_size _ _ _ _))
          (size_smul_le l κ x z ht.1 ht.2.le) m
      · exact pow_nonneg (hl.trans (le_size _ _ _ _)) m
    rw [Real.norm_eq_abs]
    refine (abs_J_cons_le y I v _ _ hunit).trans_eq ?_
    ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => J D V E I v (t • z))
    (f' := fun t => ∑ y : g.X,
      J D V E (Fin.cons (.inl y) I) (Fin.cons (euclidSite z y, 0) v) (t • z))
    (fun t _ => (hasDerivAt_J hf I v z t).hasDerivWithinAt) hbound
  rw [one_smul, zero_smul, Real.norm_eq_abs] at hmvt
  have h1 : |J D V E I v z| ≤ |J D V E I v 0| + A * S ^ m * (S - l) := by
    have := abs_sub_abs_le_abs_sub (J D V E I v z) (J D V E I v 0)
    linarith
  have h2 : l ^ (m+1) ≤ S ^ m * l := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hlS m) hl
  calc |J D V E I v z| ≤ A * l ^ (m+1) + A * S ^ m * (S - l) :=
        h1.trans (add_le_add h0 le_rfl)
    _ ≤ A * (S ^ m * l) + A * S ^ m * (S - l) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hA0) le_rfl
    _ = A * S ^ (m+1) := by rw [pow_succ]; ring

/-- The jets of orders one to three at every `z`, from the jets of order four everywhere and
the lower orders at zero. -/
theorem pointwise (hf : GradCoordinateMoments.Field D V E) (x : g.X) {K c l : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (h4 : ∀ I : Fin 4 → g.X ⊕ g.Y, (∃ i, I i = .inl x) →
      ∀ v : Fin 4 → Amb d × Amb (d+1), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ z,
        |J D V E I v z| ≤ K * Real.exp (-c * Compact.diameter (blockLabel g ∘ I)))
    (h0 : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ I : Fin j → g.X ⊕ g.Y, (∃ i, I i = .inl x) →
      ∀ v : Fin j → Amb d × Amb (d+1), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        |J D V E I v 0| ≤
          K * Real.exp (-c * Compact.diameter (blockLabel g ∘ I)) * l ^ (4-j))
    {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (I : Fin j → g.X ⊕ g.Y) (hI : ∃ i, I i = .inl x)
    (v : Fin j → Amb d × Amb (d+1)) (hv : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1)
    (z : EuclidCoords g.X d) :
    |J D V E I v z| ≤
      K * Real.exp (-(c/8) * Compact.diameter (blockLabel g ∘ I)) *
        size l (c/8) x z ^ (4-j) := by
  have weaken {c₁ c₂ n : ℝ} (h : c₂ ≤ c₁) (hn : 0 ≤ n) :
      K * Real.exp (-c₁ * n) ≤ K * Real.exp (-c₂ * n) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg h) hn)) hK
  have hzero (j : ℕ) (h1 : 1 ≤ j) (h3 : j ≤ 3) {c' : ℝ} (hc' : c' ≤ c)
      (I : Fin j → g.X ⊕ g.Y) (hI : ∃ i, I i = .inl x) (v : Fin j → Amb d × Amb (d+1))
      (hv : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) :
      |J D V E I v 0| ≤
        K * Real.exp (-c' * Compact.diameter (blockLabel g ∘ I)) * l ^ (4-j) :=
    (h0 j h1 h3 I hI v hv).trans (mul_le_mul_of_nonneg_right
      (weaken hc' (Nat.cast_nonneg _)) (pow_nonneg hl _))
  have s3 : ∀ I : Fin 3 → g.X ⊕ g.Y, (∃ i, I i = .inl x) →
      ∀ v : Fin 3 → Amb d × Amb (d+1), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ z,
        |J D V E I v z| ≤ K * Real.exp (-(c/2) * Compact.diameter (blockLabel g ∘ I)) *
          size l (c/8) x z ^ 1 := by
    intro I hI v hv z
    refine step hf x (m := 0) hK hc hl (by linarith) (fun I' hI' v' hv' z' => ?_) I hI v hv
      (hzero 3 (by norm_num) le_rfl (by linarith) I hI v hv) z
    rw [pow_zero, mul_one]
    exact h4 I' hI' v' hv' z'
  have s2 : ∀ I : Fin 2 → g.X ⊕ g.Y, (∃ i, I i = .inl x) →
      ∀ v : Fin 2 → Amb d × Amb (d+1), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ z,
        |J D V E I v z| ≤ K * Real.exp (-(c/2/2) * Compact.diameter (blockLabel g ∘ I)) *
          size l (c/8) x z ^ 2 := fun I hI v hv z =>
    step hf x (m := 1) hK (by linarith) hl (by linarith) s3 I hI v hv
      (hzero 2 (by norm_num) (by norm_num) (by linarith) I hI v hv) z
  have s1 : ∀ I : Fin 1 → g.X ⊕ g.Y, (∃ i, I i = .inl x) →
      ∀ v : Fin 1 → Amb d × Amb (d+1), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ z,
        |J D V E I v z| ≤ K * Real.exp (-(c/2/2/2) * Compact.diameter (blockLabel g ∘ I)) *
          size l (c/8) x z ^ 3 := fun I hI v hv z =>
    step hf x (m := 2) hK (by linarith) hl (by linarith) s2 I hI v hv
      (hzero 1 le_rfl (by norm_num) (by linarith) I hI v hv) z
  have hS : 0 ≤ size l (c/8) x z ^ (4-j) := pow_nonneg (hl.trans (le_size _ _ _ _)) _
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact (s1 I hI v hv z).trans
      (mul_le_mul_of_nonneg_right (weaken (by linarith) (Nat.cast_nonneg _)) hS)
  · exact (s2 I hI v hv z).trans
      (mul_le_mul_of_nonneg_right (weaken (by linarith) (Nat.cast_nonneg _)) hS)
  · exact (s3 I hI v hv z).trans
      (mul_le_mul_of_nonneg_right (weaken (by linarith) (Nat.cast_nonneg _)) hS)

end SigmaModel.GradTaylorJetsLaw
