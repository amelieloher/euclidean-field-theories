module

public import SigmaModel.Proofs.Cal.PosteriorCovariance.Geometry
public import SigmaModel.Proofs.Cal.PosteriorCovariance.Chain
public import SigmaModel.Proofs.Cal.PosteriorCovariance.Completion

/-!
# The iteration over depth
For `CalPosteriorCovariance`, P2:L4701–4706: the conditional mean of a test given the field of a
level is replaced by a function of the sites near the descendants of its set, and the covariances
of the single reverse steps are added from the fine end.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalPosteriorCovariance

open Compact Stiff Cal

/-- The radius of agreement at depth `d` for two sets at distance `δ`. -/
@[expose] def rad (δ d : ℕ) : ℕ := (δ * 3 ^ d + 7) / 8

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- What the iteration uses: the Markov chain, the supports, and the one-step bounds of
agreement and covariance, already summable in the depth below the starting level `i`. -/
structure Frame (E : Reference D true) (r : Cal.Rules) (i : Fin (s.J+1))
    (A B : Finset (s.LevelSite true i)) (δ : ℕ) (M : ℝ) : Prop where
  markov : E.Markov
  law : E.LawEquations r.t
  support : ∀ m : Fin s.J, ∀ V ∈ levelSupport D r.t true m.succ,
    IsProbabilityMeasure (α := Level s true m.castSucc) (E.reverse.steps m V) ∧
      ∀ᵐ U : Level s true m.castSucc ∂E.reverse.steps m V,
        U ∈ levelSupport D r.t true m.castSucc
  appSupport : ∀ V ∈ outputSupport s true i r.a₂ r.cut,
    ∀ᵐ U ∂E.appendReverse i V, U ∈ levelSupport D r.t true i
  scale : 10 ≤ s.L
  far : 48 ≤ δ
  sep : ∀ a ∈ A, ∀ b ∈ B, δ ≤ siteDist a b
  neA : A.Nonempty
  neB : B.Nonempty
  nonneg : 0 ≤ M
  agree : ∀ u : ReverseStep s, u.source ≤ i →
    letI := s.levelNeZero hs true u.source
    ∀ X : Finset (s.LevelSite true u.source), X.Nonempty →
    X.card ≤ (A.card + B.card) * (δ+1) ^ 2 * s.L ^ (2 * (i.val - u.source.val)) →
    ∀ F : Level s true u.target → ℝ, Measurable F → (∀ q, |F q| ≤ 1) →
    (∀ q q', Set.EqOn q q' (descendants s hs true u.target u.source X) → F q = F q') →
    ∀ V ∈ u.support D r true, ∀ V' ∈ u.support D r true,
    Set.EqOn V V' (Compact.neighbourhood X (rad δ (i.val - u.source.val))) →
      |(∫ q, F q ∂u.kernel E V) - ∫ q, F q ∂u.kernel E V'| ≤
        M * (1/2) ^ (i.val - u.source.val)
  cov : ∀ u : ReverseStep s, u.source ≤ i →
    letI := s.levelNeZero hs true u.source
    ∀ X Y : Finset (s.LevelSite true u.source), X.Nonempty → Y.Nonempty →
    X.card + Y.card ≤
      (A.card + B.card) * (δ+1) ^ 2 * s.L ^ (2 * (i.val - u.source.val)) →
    (∀ x ∈ X, ∀ y ∈ Y, δ * 3 ^ (i.val - u.source.val) ≤ 8 * siteDist x y) →
    ∀ F G : Level s true u.target → ℝ, Measurable F → Measurable G → (∀ q, |F q| ≤ 1) →
    (∀ q, |G q| ≤ 1) →
    (∀ q q', Set.EqOn q q' (descendants s hs true u.target u.source X) → F q = F q') →
    (∀ q q', Set.EqOn q q' (descendants s hs true u.target u.source Y) → G q = G q') →
    ∀ V ∈ u.support D r true,
      |(∫ q, F q * G q ∂u.kernel E V) -
          (∫ q, F q ∂u.kernel E V) * ∫ q, G q ∂u.kernel E V| ≤
        M * (1/2) ^ (i.val - u.source.val)

variable {E : Reference D true} {r : Cal.Rules} {i : Fin (s.J+1)}
  {A B : Finset (s.LevelSite true i)} {δ : ℕ} {M : ℝ}

theorem Frame.symm (h : Frame E r i A B δ M) : Frame E r i B A δ M where
  markov := h.markov
  law := h.law
  support := h.support
  appSupport := h.appSupport
  scale := h.scale
  far := h.far
  sep b hb a ha := by
    rw [Bg.PathGeometry.dist_comm]
    exact h.sep a ha b hb
  neA := h.neB
  neB := h.neA
  nonneg := h.nonneg
  agree := by
    rw [add_comm B.card]
    exact h.agree
  cov := by
    rw [add_comm B.card]
    exact h.cov

private theorem isMarkov_kernel (hM : E.Markov) (u : ReverseStep s) :
    IsMarkovKernel (u.kernel E) := by
  rcases u with (_ | m) | m
  · exact hM.2.1
  · exact hM.2.2.2.1 m
  · exact hM.2.2.2.2.1 m

private theorem isClosed_support (u : ReverseStep s) : IsClosed (u.support D r true) := by
  rcases u with (_ | m) | m <;> exact isClosed_closure

/-- One step with a local test, replaced by a function of the sites near the set. -/
theorem Frame.localise (h : Frame E r i A B δ M) (u : ReverseStep s) (hu : u.source ≤ i)
    (X : Finset (s.LevelSite true u.source)) (hX : X.Nonempty)
    (hcard : X.card ≤ (A.card + B.card) * (δ+1) ^ 2 * s.L ^ (2 * (i.val - u.source.val)))
    (F : Level s true u.target → ℝ) (hF : Measurable F) (hF1 : ∀ q, |F q| ≤ 1)
    (hloc : ∀ q q', Set.EqOn q q' (descendants s hs true u.target u.source X) → F q = F q') :
    letI := s.levelNeZero hs true u.source
    ∃ F' : Level s true u.source → ℝ, Measurable F' ∧ (∀ q, |F' q| ≤ 1) ∧
      (∀ q q', Set.EqOn q q' (Compact.neighbourhood X (rad δ (i.val - u.source.val))) →
        F' q = F' q') ∧
      ∀ V ∈ u.support D r true,
        |(∫ q, F q ∂u.kernel E V) - F' V| ≤ M * (1/2) ^ (i.val - u.source.val) := by
  have := s.levelNeZero hs true u.source
  have := isMarkov_kernel h.markov u
  have hH : Measurable fun V => ∫ q, F q ∂u.kernel E V :=
    (hF.stronglyMeasurable.integral_kernel (κ := u.kernel E)).measurable
  obtain ⟨F', hF', hF'1, hF'loc, hF'S⟩ := exists_window_completion (u.support D r true)
    (isClosed_support u) (Compact.neighbourhood X (rad δ (i.val - u.source.val)) : Set _)
    (fun V => ∫ q, F q ∂u.kernel E V) hH 1 (fun V => abs_integral_le_one hF1)
  refine ⟨F', hF', hF'1, hF'loc, fun V hV => ?_⟩
  obtain ⟨V', hV', heq, e⟩ := hF'S V hV
  rw [e]
  exact h.agree u hu X hX hcard F hF hF1 hloc V hV V' hV' heq

/-- The sites near the descendants of a set are few. -/
theorem card_small (hδ : 48 ≤ δ) {k : Fin (s.J+1)} (hk : k ≤ i)
    (Z : Finset (s.LevelSite true i)) (R : ℕ)
    (hR : 4 * R ≤ (δ + 24) * s.L ^ (i.val - k.val)) :
    letI := s.levelNeZero hs true k
    (Compact.neighbourhood (descendants s hs true k i Z) R).card ≤
      Z.card * (δ+1) ^ 2 * s.L ^ (2 * (i.val - k.val)) := by
  have := s.levelNeZero hs true k
  refine (card_neighbourhood_descendants_le hk Z R).trans ?_
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
  set K := s.L ^ (i.val - k.val)
  have h4 : R / K ≤ δ / 4 + 7 := by
    refine Nat.div_le_of_le_mul ?_
    have : (δ + 24) * K ≤ 4 * (K * (δ / 4 + 7)) := by
      rw [mul_comm, show 4 * (K * (δ / 4 + 7)) = K * (4 * (δ / 4 + 7)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_left (hR.trans this) (by norm_num)
  omega

/-- The bound of the localisation of the conditional mean of a test at the level `m`. -/
@[expose] def Localised (E : Reference D true) (r : Cal.Rules) (i : Fin (s.J+1))
    (Z : Finset (s.LevelSite true i)) (δ : ℕ) (M : ℝ) (t : Target s)
    (f : Level s true t.level → ℝ) (m : Fin (s.J+1)) : Prop :=
  letI := s.levelNeZero hs true m
  ∃ F : Level s true m → ℝ, Measurable F ∧ (∀ q, |F q| ≤ 1) ∧
    (∃ R : ℕ, 4 * R ≤ δ * 3 ^ (i.val - m.val) + 24 ∧
      ∀ q q', Set.EqOn q q' (Compact.neighbourhood (descendants s hs true m i Z) R) →
        F q = F q') ∧
    ∀ U ∈ levelSupport D r.t true m,
      |levelMean E t f m U - F U| ≤ 2 * M * (1/2) ^ (i.val - m.val)

private theorem four_rad (δ d : ℕ) : 4 * rad δ d ≤ δ * 3 ^ d + 24 := by
  unfold rad
  omega

private theorem loc_base (h : Frame E r i A B δ M) (Z : Finset (s.LevelSite true i))
    (hZ : Z.Nonempty) (hZc : Z.card ≤ A.card + B.card) (t : Target s)
    (f : Level s true t.level → ℝ) (hf : LocalTest hs true i Z t f) (hf1 : ∀ q, |f q| ≤ 1)
    (ht : t.level ≤ i) : Localised E r i Z δ M t f t.level := by
  cases t with
  | some k =>
    change Localised E r i Z δ M (some k) f k
    have := s.levelNeZero hs true k
    have : NeZero (s.sideAt true (Target.level (some k : Target s)).val) :=
      s.levelNeZero hs true _
    refine ⟨f, hf.1, hf1, ⟨0, by omega, fun q q' hq => hf.2 q q' (hq.mono ?_)⟩,
      fun U hU => ?_⟩
    · exact Finset.coe_subset.mpr (subset_neighbourhood _ _)
    · rw [levelMean_self h.markov h.law k f hU, sub_self, abs_zero]
      have := h.nonneg
      positivity
  | none =>
    change Localised E r i Z δ M none f 0
    have := s.levelNeZero hs true (0 : Fin (s.J+1))
    have h0 : (0 : Fin (s.J+1)) ≤ i := Fin.zero_le _
    have hcard : (descendants s hs true 0 i Z).card ≤
        (A.card + B.card) * (δ+1) ^ 2 * s.L ^ (2 * (i.val - (0 : Fin (s.J+1)).val)) := by
      refine (card_descendants_le h0 Z).trans (Nat.mul_le_mul_right _ ?_)
      exact hZc.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hloc : ∀ q q' : Level s true 0,
        Set.EqOn q q' (descendants s hs true 0 0 (descendants s hs true 0 i Z)) →
          f q = f q' := by
      intro q q' hq
      rw [descendants_self] at hq
      exact hf.2 q q' hq
    obtain ⟨F, hF, hF1, hFloc, hFe⟩ := h.localise (.inl none) h0 _
      (descendants_nonempty h0 hZ) hcard f hf.1 hf1 hloc
    refine ⟨F, hF, hF1, ⟨rad δ i.val, four_rad _ _, hFloc⟩, fun U hU => ?_⟩
    have e : levelMean E none f (0 : Fin (s.J+1)) U =
        ∫ q : Level s true 0, f q ∂E.reverse.initial U :=
      integral_initial h.markov h.law hU hf.1
    rw [e]
    refine (hFe U hU).trans ?_
    have := h.nonneg
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- One change of level, seen from the fine level: the parents of the window and the data of the
step at depth `d = i - (k+1)`. -/
private theorem window_step (h : Frame E r i A B δ M) (Z : Finset (s.LevelSite true i))
    (hZ : Z.Nonempty) (k : Fin s.J) (hk : k.succ ≤ i) (R : ℕ)
    (hR : 4 * R ≤ δ * 3 ^ (i.val - k.val) + 24) :
    letI := s.levelNeZero hs true k.castSucc
    letI := s.levelNeZero hs true k.succ
    let W := Compact.neighbourhood (descendants s hs true k.castSucc i Z) R
    let X := W.image (Cal.ancestor s true k.castSucc k.succ)
    X.Nonempty ∧ X ⊆ Compact.neighbourhood (descendants s hs true k.succ i Z) (R / s.L + 2) ∧
      X.card ≤ Z.card * (δ+1) ^ 2 * s.L ^ (2 * (i.val - k.succ.val)) ∧
      W ⊆ descendants s hs true k.castSucc k.succ X ∧
      40 * (R / s.L + 2) ≤ 3 * (δ * 3 ^ (i.val - k.succ.val)) + 104 := by
  have := s.levelNeZero hs true k.castSucc
  have := s.levelNeZero hs true k.succ
  intro W X
  have h1 : k.castSucc ≤ k.succ := (Fin.castSucc_lt_succ (i := k)).le
  have hki : k.castSucc ≤ i := h1.trans hk
  have hd : i.val - k.val = (i.val - k.succ.val) + 1 := by
    have : k.val + 1 ≤ i.val := hk
    rw [Fin.val_succ]
    omega
  have hL := h.scale
  have hρ : 40 * (R / s.L + 2) ≤ 3 * (δ * 3 ^ (i.val - k.succ.val)) + 104 := by
    have : R / s.L ≤ R / 10 := Nat.div_le_div_left hL (by norm_num)
    rw [hd, pow_succ, ← mul_assoc] at hR
    omega
  have hsub : X ⊆ Compact.neighbourhood (descendants s hs true k.succ i Z) (R / s.L + 2) := by
    have e : k.succ.val - k.castSucc.val = 1 := by simp
    have := image_ancestor_subset (hs := hs) h1 hk Z R
    rwa [e, pow_one] at this
  refine ⟨?_, hsub, ?_, fun x hx => mem_descendants.mpr (Finset.mem_image_of_mem _ hx), hρ⟩
  · exact ((descendants_nonempty hki hZ).mono (subset_neighbourhood _ _)).image _
  · refine (Finset.card_le_card hsub).trans (card_small h.far hk Z _ ?_)
    set K := s.L ^ (i.val - k.succ.val) with hK
    have h3 : 3 ^ (i.val - k.succ.val) ≤ K := Nat.pow_le_pow_left (by omega) _
    have h4 : δ * 3 ^ (i.val - k.succ.val) ≤ δ * K := Nat.mul_le_mul_left _ h3
    have h5 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    rw [add_mul]
    omega

/-- The conditional mean of a local test is local at every level up to `i`. -/
theorem localised (h : Frame E r i A B δ M) (Z : Finset (s.LevelSite true i))
    (hZ : Z.Nonempty) (hZc : Z.card ≤ A.card + B.card) (t : Target s)
    (f : Level s true t.level → ℝ) (hf : LocalTest hs true i Z t f) (hf1 : ∀ q, |f q| ≤ 1)
    (m : Fin (s.J+1)) : t.level ≤ m → m ≤ i → Localised E r i Z δ M t f m := by
  induction m using Fin.induction with
  | zero =>
    intro htm hmi
    have e : t.level = 0 := le_antisymm htm (Fin.zero_le _)
    have := loc_base h Z hZ hZc t f hf hf1 (htm.trans hmi)
    rwa [e] at this
  | succ k ih =>
    intro htm hmi
    by_cases htk : t.level ≤ k.castSucc
    swap
    · have e : t.level = k.succ :=
        le_antisymm htm (Fin.castSucc_lt_iff_succ_le.mp (not_le.mp htk))
      have := loc_base h Z hZ hZc t f hf hf1 (htm.trans hmi)
      rwa [e] at this
    have hcs : k.castSucc ≤ k.succ := (Fin.castSucc_lt_succ (i := k)).le
    obtain ⟨F, hF, hF1, ⟨R, hR, hFloc⟩, hFe⟩ := ih htk (hcs.trans hmi)
    have := s.levelNeZero hs true k.castSucc
    have := s.levelNeZero hs true k.succ
    obtain ⟨hX, hXsub, hXcard, hWX, hρ⟩ := window_step h Z hZ k hmi R hR
    set X := (Compact.neighbourhood (descendants s hs true k.castSucc i Z) R).image
      (Cal.ancestor s true k.castSucc k.succ) with hXdef
    have hd : i.val - k.castSucc.val = (i.val - k.succ.val) + 1 := by
      have : k.val + 1 ≤ i.val := hmi
      rw [Fin.val_succ, Fin.val_castSucc]
      omega
    have hXcard' : X.card ≤
        (A.card + B.card) * (δ+1) ^ 2 * s.L ^ (2 * (i.val - k.succ.val)) :=
      hXcard.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hZc))
    have : NeZero (s.sideAt true (ReverseStep.source (.inl (some k) : ReverseStep s)).val) :=
      s.levelNeZero hs true _
    obtain ⟨F', hF', hF'1, hF'loc, hF'e⟩ := h.localise (.inl (some k)) hmi X hX hXcard' F hF hF1
      (fun q q' hq => hFloc q q' (hq.mono (Finset.coe_subset.mpr hWX)))
    refine ⟨F', hF', hF'1, ⟨R / s.L + 2 + rad δ (i.val - k.succ.val), ?_, ?_⟩, fun V hV => ?_⟩
    · have : 8 * rad δ (i.val - k.succ.val) ≤ δ * 3 ^ (i.val - k.succ.val) + 7 := by
        unfold rad
        omega
      omega
    · refine fun q q' hq => hF'loc q q' (hq.mono (Finset.coe_subset.mpr fun x hx => ?_))
      obtain ⟨y, hy, hxy⟩ := mem_neighbourhood.mp hx
      obtain ⟨a, ha, hya⟩ := mem_neighbourhood.mp (hXsub hy)
      refine mem_neighbourhood.mpr ⟨a, ha, ?_⟩
      refine (Bg.PathGeometry.dist_triangle x y a).trans ?_
      exact (Nat.add_le_add hxy hya).trans (le_of_eq (Nat.add_comm _ _))
    · obtain ⟨hK, hKS⟩ := h.support k V hV
      have e := levelMean_step h.markov h.law k hV hK t hf.1 hf1 htk
      have m1 := measurable_levelMean E t hf.1 k.castSucc
      have b1 := abs_levelMean_le h.markov t hf1 k.castSucc
      set κ : Measure (Level s true k.castSucc) := E.reverse.steps k V with hκ
      have : IsProbabilityMeasure κ := hK
      have e1 : |levelMean E t f k.succ V - ∫ U, F U ∂κ| ≤
          2 * M * (1/2) ^ (i.val - k.castSucc.val) := by
        rw [e]
        exact abs_integral_sub_le hKS (integrable_of_abs_le_one m1 b1)
          (integrable_of_abs_le_one hF hF1) hFe
      have e2 : |(∫ U, F U ∂κ) - F' V| ≤ M * (1/2) ^ (i.val - k.succ.val) := hF'e V hV
      have e3 : 2 * M * (1/2 : ℝ) ^ (i.val - k.castSucc.val) =
          M * (1/2) ^ (i.val - k.succ.val) := by
        rw [hd, pow_succ]
        ring
      refine (abs_sub_le _ (∫ U, F U ∂κ) _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
      rw [e3]
      ring

/-- The covariance of the two tests given the field of the level `m`. -/
@[expose] def CovBound (E : Reference D true) (r : Cal.Rules) (i : Fin (s.J+1)) (M : ℝ)
    (t t' : Target s) (f : Level s true t.level → ℝ) (g : Level s true t'.level → ℝ)
    (m : Fin (s.J+1)) : Prop :=
  ∀ U ∈ levelSupport D r.t true m,
    |pairMean E t t' f g m U - levelMean E t f m U * levelMean E t' g m U| ≤
      10 * M * (1/2) ^ (i.val - m.val)

private theorem cov_base (h : Frame E r i A B δ M) (t t' : Target s)
    (f : Level s true t.level → ℝ) (g : Level s true t'.level → ℝ)
    (hf : LocalTest hs true i A t f) (hg : LocalTest hs true i B t' g)
    (hf1 : ∀ q, |f q| ≤ 1) (hg1 : ∀ q, |g q| ≤ 1) (ho : t' = none → t = none) :
    CovBound E r i M t t' f g t'.level := by
  have hM := h.nonneg
  cases t' with
  | some k =>
    change CovBound E r i M t (some k) f g k
    intro U hU
    rw [pairMean_self h.law t k f g hU, levelMean_self h.markov h.law k g hU, sub_self,
      abs_zero]
    positivity
  | none =>
    obtain rfl := ho rfl
    change CovBound E r i M none none f g 0
    intro U hU
    have := s.levelNeZero hs true (0 : Fin (s.J+1))
    have h0 : (0 : Fin (s.J+1)) ≤ i := Fin.zero_le _
    set X := descendants s hs true 0 i A with hX
    set Y := descendants s hs true 0 i B with hY
    have hcard : X.card + Y.card ≤
        (A.card + B.card) * (δ+1) ^ 2 * s.L ^ (2 * (i.val - (0 : Fin (s.J+1)).val)) := by
      refine (add_le_add (card_descendants_le h0 A) (card_descendants_le h0 B)).trans ?_
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
    have hsep : ∀ x ∈ X, ∀ y ∈ Y,
        δ * 3 ^ (i.val - (0 : Fin (s.J+1)).val) ≤ 8 * siteDist x y := by
      intro x hx y hy
      have hs' := separation hs h0 A B δ h.sep 0 0 x y (subset_neighbourhood _ _ hx)
        (subset_neighbourhood _ _ hy)
      set K := s.L ^ (i.val - (0 : Fin (s.J+1)).val)
      have h3 : 3 ^ (i.val - (0 : Fin (s.J+1)).val) ≤ K :=
        Nat.pow_le_pow_left (by have := h.scale; omega) _
      have h4 : 48 * K ≤ δ * K := Nat.mul_le_mul_right _ h.far
      have h5 := Nat.mul_le_mul_left δ h3
      omega
    have loc : ∀ (Z : Finset (s.LevelSite true i)) (F : Level s true 0 → ℝ),
        (∀ q q', Set.EqOn q q' (descendants s hs true 0 i Z) → F q = F q') →
        ∀ q q' : Level s true 0,
          Set.EqOn q q' (descendants s hs true 0 0 (descendants s hs true 0 i Z)) →
            F q = F q' := by
      intro Z F hF q q' hq
      rw [descendants_self] at hq
      exact hF q q' hq
    have hc := h.cov (.inl none) h0 X Y (descendants_nonempty h0 h.neA)
      (descendants_nonempty h0 h.neB) hcard hsep f g hf.1 hg.1 hf1 hg1 (loc A f hf.2)
      (loc B g hg.2) U hU
    have e1 : levelMean E none f (0 : Fin (s.J+1)) U =
        ∫ q : Level s true 0, f q ∂E.reverse.initial U :=
      integral_initial h.markov h.law hU hf.1
    have e2 : levelMean E none g (0 : Fin (s.J+1)) U =
        ∫ q : Level s true 0, g q ∂E.reverse.initial U :=
      integral_initial h.markov h.law hU hg.1
    have e3 : pairMean E none none f g (0 : Fin (s.J+1)) U =
        ∫ q : Level s true 0, f q * g q ∂E.reverse.initial U :=
      integral_initial h.markov h.law hU (h := fun q : Level s true 0 => f q * g q)
        (hf.1.mul hg.1)
    rw [e1, e2, e3]
    refine hc.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- The covariances of the steps add up to a multiple of the geometric factor. -/
theorem covBound (h : Frame E r i A B δ M) (t t' : Target s)
    (f : Level s true t.level → ℝ) (g : Level s true t'.level → ℝ)
    (hf : LocalTest hs true i A t f) (hg : LocalTest hs true i B t' g)
    (hf1 : ∀ q, |f q| ≤ 1) (hg1 : ∀ q, |g q| ≤ 1) (htt : t.level ≤ t'.level)
    (ho : t' = none → t = none)
    (m : Fin (s.J+1)) : t'.level ≤ m → m ≤ i → CovBound E r i M t t' f g m := by
  induction m using Fin.induction with
  | zero =>
    intro htm _
    have e : t'.level = 0 := le_antisymm htm (Fin.zero_le _)
    have := cov_base h t t' f g hf hg hf1 hg1 ho
    rwa [e] at this
  | succ k ih =>
    intro htm hmi
    by_cases htk : t'.level ≤ k.castSucc
    swap
    · have e : t'.level = k.succ :=
        le_antisymm htm (Fin.castSucc_lt_iff_succ_le.mp (not_le.mp htk))
      have := cov_base h t t' f g hf hg hf1 hg1 ho
      rwa [e] at this
    intro V hV
    have htk0 : t.level ≤ k.castSucc := htt.trans htk
    have hcs : k.castSucc ≤ k.succ := (Fin.castSucc_lt_succ (i := k)).le
    have hci : k.castSucc ≤ i := hcs.trans hmi
    have hIH := ih htk hci
    have hAc : A.card ≤ A.card + B.card := Nat.le_add_right _ _
    have hBc : B.card ≤ A.card + B.card := Nat.le_add_left _ _
    obtain ⟨F, hF, hF1, ⟨R, hR, hFloc⟩, hFe⟩ :=
      localised h A h.neA hAc t f hf hf1 k.castSucc htk0 hci
    obtain ⟨G, hG, hG1, ⟨R', hR', hGloc⟩, hGe⟩ :=
      localised h B h.neB hBc t' g hg hg1 k.castSucc htk hci
    have := s.levelNeZero hs true k.castSucc
    have := s.levelNeZero hs true k.succ
    obtain ⟨hX, hXsub, hXcard, hWX, hρ⟩ := window_step h A h.neA k hmi R hR
    obtain ⟨hY, hYsub, hYcard, hWY, hρ'⟩ := window_step h B h.neB k hmi R' hR'
    set X := (Compact.neighbourhood (descendants s hs true k.castSucc i A) R).image
      (Cal.ancestor s true k.castSucc k.succ) with hXdef
    set Y := (Compact.neighbourhood (descendants s hs true k.castSucc i B) R').image
      (Cal.ancestor s true k.castSucc k.succ) with hYdef
    have hd : i.val - k.castSucc.val = (i.val - k.succ.val) + 1 := by
      have : k.val + 1 ≤ i.val := hmi
      rw [Fin.val_succ, Fin.val_castSucc]
      omega
    have hcard : X.card + Y.card ≤
        (A.card + B.card) * (δ+1) ^ 2 * s.L ^ (2 * (i.val - k.succ.val)) := by
      refine (add_le_add hXcard hYcard).trans (le_of_eq ?_)
      ring
    have hsep : ∀ x ∈ X, ∀ y ∈ Y, δ * 3 ^ (i.val - k.succ.val) ≤ 8 * siteDist x y := by
      intro x hx y hy
      have hs' := separation hs hmi A B δ h.sep _ _ x y (hXsub hx) (hYsub hy)
      set K := s.L ^ (i.val - k.succ.val)
      have h3 : 3 ^ (i.val - k.succ.val) ≤ K :=
        Nat.pow_le_pow_left (by have := h.scale; omega) _
      have h4 : 48 * K ≤ δ * K := Nat.mul_le_mul_right _ h.far
      have h5 := Nat.mul_le_mul_left δ h3
      have h6 : 1 ≤ K := Nat.one_le_pow _ _ (by have := h.scale; omega)
      omega
    have hc := h.cov (.inl (some k)) hmi X Y hX hY hcard hsep F G hF hG hF1 hG1
      (fun q q' hq => hFloc q q' (hq.mono (Finset.coe_subset.mpr hWX)))
      (fun q q' hq => hGloc q q' (hq.mono (Finset.coe_subset.mpr hWY))) V hV
    obtain ⟨hK, hKS⟩ := h.support k V hV
    rw [levelMean_step h.markov h.law k hV hK t hf.1 hf1 htk0,
      levelMean_step h.markov h.law k hV hK t' hg.1 hg1 htk,
      pairMean_step h.markov h.law k hV hK t t' hf.1 hg.1 hf1 hg1 htk0 htk]
    refine (abs_cov_step_le hKS (measurable_levelMean E t hf.1 _)
      (measurable_levelMean E t' hg.1 _) hF hG (measurable_pairMean E t t' hf.1 hg.1 _)
      (abs_levelMean_le h.markov t hf1 _) (abs_levelMean_le h.markov t' hg1 _) hF1 hG1
      (abs_pairMean_le h.markov t t' hf1 hg1 _) hFe hGe hIH hc).trans (le_of_eq ?_)
    simp only [ReverseStep.source]
    rw [hd, pow_succ]
    ring

end SigmaModel.CalPosteriorCovariance
