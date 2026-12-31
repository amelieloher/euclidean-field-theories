module

public import SigmaModel.Statements.Cal.EntropySteps
public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.EntropyTransfer.Coupled
public import SigmaModel.Proofs.Cal.EntropyTransfer.Colouring
public import SigmaModel.Proofs.Cal.EntropyTransfer.Run

/-!
# The forward directions of the entropy transfer
Used for `CalEntropyTransfer` and `CalEntropyChordTransfer`, P2:L4795–4813. From
`CalRestrictedForward`: in every colour there are kernels depending on the input windows only,
which under every law of finite entropy reproduce the outputs in mean, and which are Lipschitz at
a noisy step. Summed over the colours this bounds the distance of the outputs under two laws.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyTransfer

open Compact Stiff Cal CalRestrictedCoupling

variable {s : Schedule} {hs : s.Valid}

theorem coarse_eq_target (tr : Transition s) (h : tr.isForward) : tr.coarse = tr.target := by
  cases tr with
  | backward i => exact h.elim
  | forward i => exact max_eq_right (Fin.castSucc_lt_succ (i := i)).le
  | append i undo => exact max_self i
  | terminal undo => exact max_self _

theorem image_ancestor_comp (hs : s.Valid) (i c j : Fin (s.J+1)) (hc : c = i)
    (A : Finset (s.LevelSite true i)) :
    (A.image (Cal.ancestor s true i c)).image (Cal.ancestor s true c j) =
      A.image (Cal.ancestor s true i j) := by
  subst hc
  rw [Finset.image_image]
  refine Finset.image_congr fun x _ => ?_
  simp only [Function.comp, ancestor_self hs]

/-- The square roots over the colours, by Cauchy–Schwarz. -/
theorem sum_sqrt_fibres_le {m N : ℕ} (col : Fin m → Fin N) {K : ℝ} (hK : 0 ≤ K) :
    ∑ c : Fin N, Real.sqrt (Fintype.card {a // col a = c} * K) ≤
      Real.sqrt (N * (m * K)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun c : Fin N => Real.sqrt (Fintype.card {a // col a = c} * K))
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _))
  have hsq : ∀ c : Fin N, Real.sqrt (Fintype.card {a // col a = c} * K) ^ 2 =
      Fintype.card {a // col a = c} * K := fun c =>
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hK)
  rw [Finset.sum_congr rfl fun c _ => hsq c, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv col), Fintype.card_fin]

/-- Sum of the bounds of the colour classes. -/
theorem sum_colours_le {m N : ℕ} (col : Fin m → Fin N) (f δ : Fin m → ℝ) {K L p : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h : ∀ c : Fin N, ∑ a : {a // col a = c}, f a.val ≤
      ∑ a : {a // col a = c}, δ a.val +
        (2 * Real.sqrt (Fintype.card {a // col a = c} * K) +
          2 * Fintype.card {a // col a = c} * p) +
        (2 * Real.sqrt (Fintype.card {a // col a = c} * L) +
          2 * Fintype.card {a // col a = c} * p)) :
    ∑ a, f a ≤ ∑ a, δ a + 2 * Real.sqrt (N * (m * K)) + 2 * Real.sqrt (N * (m * L)) +
      4 * m * p := by
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h c
  have hcard : ∑ c : Fin N, (Fintype.card {a // col a = c} : ℝ) = m := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv col), Fintype.card_fin]
  have h1 := sum_sqrt_fibres_le col hK
  have h2 := sum_sqrt_fibres_le col hL
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Fintype.sum_fiberwise, hcard] at hsum
  linarith

/-- The mean distance of the outputs of a forward transition under two laws of finite entropy,
given for each window a bound `δ` for the distance of the laws restored from the inputs by any
kernel with the Lipschitz property of the restricted step, P2:L4780–4813. -/
theorem forward_mean.{u, v} (fwd : CalRestrictedForward.Stmt) :
    ForLargeRules fun r =>
      ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℕ, 1 ≤ s₀ ∧
      ∀ radius ≥ s₀, ∃ Cs : ℝ, 0 < Cs ∧ ∃ N : ℕ,
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r →
      ∀ tr : Transition s, tr.isForward → depth tr.source ≤ k → depth tr.target ≤ k →
      ∀ m : ℕ, ∀ A : Fin m → Finset (s.LevelSite true tr.target),
      tr.windowsValid true A diam mult →
      ∀ (W : Type u) [MeasurableSpace W] (w : Run s true → W) (v : W → Level s true tr.source),
        Measurable w → ∀ hv : Measurable v, (∀ z, v (w z) = tr.input E z) →
      ∀ (K0 : Kernel (Level s true tr.source) (Level s true tr.target)) [IsMarkovKernel K0],
        E.P.map (fun z => (w z, tr.result E z)) = E.P.map w ⊗ₘ K0.comap v hv →
      ∀ (Y : Fin m → Type v) [∀ a, MeasurableSpace (Y a)] (keep : ∀ a, W → Y a),
        (∀ a, Measurable (keep a)) →
      ∀ (T S : Measure (Run s true)), IsProbabilityMeasure T → IsProbabilityMeasure S →
        klDiv T E.P ≠ ∞ → klDiv S E.P ≠ ∞ →
      ∀ δ : Fin m → ℝ,
        (∀ a (κ : Kernel (Config (tr.inputWindow hs true (A a) (2*radius)) s.n)
            (Config (A a) s.n)), IsMarkovKernel κ →
          (∀ i : Fin s.J, tr = Transition.forward i →
            ∀ v ∈ levelSupport D r.t true tr.source,
            ∀ v' ∈ levelSupport D r.t true tr.source,
              (Bg.tv (κ (restrictField _ v)) (κ (restrictField _ v'))).toReal ≤ Cs *
                (⨆ x : tr.inputWindow hs true (A a) (2*radius),
                  ‖(v x.val : Amb s.n) - (v' x.val : Amb s.n)‖)) →
          (Bg.tv
              (lift κ ∘ₘ T.map (fun z => (keep a (w z),
                restrictField (tr.inputWindow hs true (A a) (2*radius)) (tr.input E z))))
              (lift κ ∘ₘ S.map (fun z => (keep a (w z),
                restrictField (tr.inputWindow hs true (A a) (2*radius)) (tr.input E z))))).toReal
            ≤ δ a) →
        ∑ a, (Bg.tv
            (T.map (fun z => (keep a (w z), restrictField (A a) (tr.result E z))))
            (S.map (fun z => (keep a (w z), restrictField (A a) (tr.result E z))))).toReal ≤
          ∑ a, δ a + 2 * Real.sqrt (N * (m * (klDiv T E.P).toReal)) +
            2 * Real.sqrt (N * (m * (klDiv S E.P).toReal)) +
            4 * m * Real.exp (-c * radius) := by
  refine Cal.forLargeRules_mono ?_ fwd
  rintro r - ⟨H₀, hH₀, h⟩
  refine ⟨H₀, hH₀, fun H hH k diam mult => ?_⟩
  obtain ⟨c, hc, s₀, hs₀, h⟩ := h H hH k diam mult
  refine ⟨c, hc, s₀, hs₀, fun radius hrad => ?_⟩
  obtain ⟨Cs, hCs, h⟩ := h radius hrad
  refine ⟨Cs, hCs, colours diam mult radius, ?_⟩
  intro s hs D hHs E hE tr htr hsource htarget m A hA W _ w v hw hv hvw K0 _ hK0 Y _ keep hkeep
    T S _ _ hkT hkS δ hδ
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hleg : ∀ j : Fin s.J, (s.grid hs true j).Legal := by
    obtain ⟨-, -, -, -, -, -, -, -, hobs, -⟩ := hE.1
    exact fun j => (hobs true j).1
  have hcoarse := coarse_eq_target tr htr
  have := s.levelNeZero hs true tr.coarse
  have hlast : ∀ a, ((A a).image (Cal.ancestor s true tr.target tr.coarse)).image
      (Cal.ancestor s true tr.coarse (Fin.last s.J)) =
        (A a).image (Cal.ancestor s true tr.target (Fin.last s.J)) := fun a =>
    image_ancestor_comp hs _ _ _ hcoarse (A a)
  obtain ⟨col, hcol⟩ := exists_colouring (hs := hs) hleg tr.coarse
    (fun a => (A a).image (Cal.ancestor s true tr.target tr.coarse)) diam mult radius
    (fun a => (hA.1 a).1.image _) (fun a => (hlast a).symm ▸ (hA.1 a).2)
    (fun y => by simpa only [hlast] using hA.2 y)
  refine sum_colours_le col _ δ ENNReal.toReal_nonneg ENNReal.toReal_nonneg fun q => ?_
  set n := Fintype.card {a // col a = q} with hn
  let e : Fin n ≃ {a // col a = q} := (Fintype.equivFin _).symm
  have hA' : tr.windowsValid true (fun j => A (e j).val) diam mult := by
    refine ⟨fun j => hA.1 _, fun y => ?_⟩
    refine le_trans ?_ (hA.2 y)
    refine Finset.card_le_card_of_injOn (fun j => (e j).val) (fun j hj => ?_)
      (fun j _ j' _ hjj => e.injective (Subtype.val_injective hjj))
    simpa using hj
  obtain ⟨κ, μ, K, hκ, hKm, hμ, h1, h2, h3, h4, h5, h6⟩ :=
    h s hs D hHs E hE tr htr hsource htarget n (fun j => A (e j).val) hA'
      (fun j j' hjj => hcol _ _ (fun hh => hjj (e.injective (Subtype.val_injective hh)))
        ((e j).2.trans (e j').2.symm))
  have : Nonempty (Sph s.n) := nonempty_spin hs
  choose ext hext hres using fun j : Fin n =>
    exists_fill (α := Sph s.n) (tr.inputWindow hs true (A (e j).val) (2*radius))
  let κ' := fun j => (κ j).comap (ext j) (hext j)
  have hκ' : ∀ j, IsMarkovKernel (κ' j) := fun j => by
    have := hκ j
    exact Kernel.IsMarkovKernel.comap _ (hext j)
  have hloc : ∀ j (u : Level s true tr.source),
      κ' j (restrictField (tr.inputWindow hs true (A (e j).val) (2*radius)) u) = κ j u := by
    intro j u
    exact h4 j _ _ fun x hx => congrFun (hres j (restrictField _ u)) ⟨x, hx⟩
  have hin := measurable_transitionInput hE tr
  have hout := measurable_transitionResult hE tr
  have hkw : ∀ j, Measurable (fun z => keep (e j).val (w z)) := fun j => (hkeep _).comp hw
  have hinp : ∀ j : Fin n, Measurable (fun z => (keep (e j).val (w z),
      restrictField (tr.inputWindow hs true (A (e j).val) (2*radius)) (tr.input E z))) :=
    fun j => (hkw j).prodMk ((measurable_restrictField _).comp hin)
  have hop : ∀ j : Fin n, Measurable (fun z => (keep (e j).val (w z),
      restrictField (A (e j).val) (tr.result E z))) :=
    fun j => (hkw j).prodMk ((measurable_restrictField _).comp hout)
  have herr : ∀ (R : Measure (Run s true)), IsProbabilityMeasure R → klDiv R E.P ≠ ∞ →
      ∑ j : Fin n, (Bg.tv
        (R.map (fun z => (keep (e j).val (w z), restrictField (A (e j).val) (tr.result E z))))
        (lift (κ' j) ∘ₘ R.map (fun z => (keep (e j).val (w z),
          restrictField (tr.inputWindow hs true (A (e j).val) (2*radius))
            (tr.input E z))))).toReal ≤
        2 * Real.sqrt (n * (klDiv R E.P).toReal) + 2 * n * Real.exp (-c * radius) := by
    intro R _ hR
    have hvwf : (fun z => v (w z)) = tr.input E := funext hvw
    have hco := coupled_error (Y := fun j => Y (e j).val) E.P R hR hw hv hout K0 hK0
      (read := fun j => restrictField (A (e j).val)) (fun j => measurable_restrictField _) κ K h3
      μ (by simpa only [hvw] using h1) (by rw [hvwf]; exact h2)
      (p := Real.exp (-c * radius)) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by
        have : (0 : ℝ) ≤ radius := Nat.cast_nonneg _
        nlinarith))
      (fun J => by
        refine (h5 J).trans_eq ?_
        rw [← Real.exp_nat_mul]
        congr 1
        ring)
      (keep := fun j => keep (e j).val) (fun j => hkeep _)
    rw [Fintype.card_fin] at hco
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hco
    have := hκ j
    have := hκ' j
    have hu : Measurable (fun z => restrictField
        (tr.inputWindow hs true (A (e j).val) (2*radius)) (tr.input E z)) :=
      (measurable_restrictField _).comp hin
    have hvm : Measurable (fun z => v (w z)) := hv.comp hw
    have hlaw : lift (κ' j) ∘ₘ R.map (fun z => (keep (e j).val (w z),
          restrictField (tr.inputWindow hs true (A (e j).val) (2*radius)) (tr.input E z))) =
        lift (κ j) ∘ₘ R.map (fun z => (keep (e j).val (w z), v (w z))) := by
      rw [lift_bind R (κ' j) (hkw j) hu, lift_bind R (κ j) (hkw j) hvm]
      have hk : (κ' j).comap _ hu = (κ j).comap _ hvm := by
        refine Kernel.ext fun z => ?_
        change κ' j (restrictField _ (tr.input E z)) = κ j (v (w z))
        rw [hvw]
        exact hloc j _
      rw [hk]
    rw [hlaw]
  have heT := herr T inferInstance hkT
  have heS := herr S inferInstance hkS
  have hmain : ∀ j : Fin n, (Bg.tv
      (T.map (fun z => (keep (e j).val (w z), restrictField (A (e j).val) (tr.result E z))))
      (S.map (fun z => (keep (e j).val (w z),
        restrictField (A (e j).val) (tr.result E z))))).toReal ≤
      δ (e j).val +
      (Bg.tv
        (T.map (fun z => (keep (e j).val (w z), restrictField (A (e j).val) (tr.result E z))))
        (lift (κ' j) ∘ₘ T.map (fun z => (keep (e j).val (w z),
          restrictField (tr.inputWindow hs true (A (e j).val) (2*radius))
            (tr.input E z))))).toReal +
      (Bg.tv
        (S.map (fun z => (keep (e j).val (w z), restrictField (A (e j).val) (tr.result E z))))
        (lift (κ' j) ∘ₘ S.map (fun z => (keep (e j).val (w z),
          restrictField (tr.inputWindow hs true (A (e j).val) (2*radius))
            (tr.input E z))))).toReal := by
    intro j
    have := hκ' j
    refine (tv_triangle_lift (κ' j) (hinp j) (hop j)).trans ?_
    refine add_le_add (add_le_add (hδ _ (κ' j) (hκ' j) fun i hi u hu u' hu' => ?_) le_rfl) le_rfl
    rw [hloc, hloc]
    exact h6 i hi j u u' hu hu'
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hmain j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  rw [← e.sum_comp, ← e.sum_comp (fun a => δ a.val)]
  linarith

end SigmaModel.CalEntropyTransfer
