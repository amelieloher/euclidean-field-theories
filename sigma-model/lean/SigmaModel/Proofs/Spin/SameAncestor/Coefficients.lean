module

public import SigmaModel.Proofs.Spin.JetRows.Basic
public import SigmaModel.Proofs.Spin.Pairings.Connected

/-! Cancellation in weighted polynomial coefficients, L3721–L3727. -/

public section

namespace SigmaModel.SpinSameAncestor

/-- The weighted absolute coefficient sum is subadditive under a finite linear combination. -/
theorem wickAnchor_sum_le {I U : Type} [Fintype I] {m : ℕ}
    (s : Finset U) (u : U → ℝ) (d : I → I → ℝ) (η : ℝ) (o : I)
    (A : U → (Fin m → I) → ℝ) :
    spinWickAnchor d η o (fun v => ∑ x ∈ s, u x * A x v) ≤
      ∑ x ∈ s, |u x| * spinWickAnchor d η o (A x) := by
  unfold spinWickAnchor
  calc
    _ ≤ ∑ v : Fin m → I, (∑ x ∈ s, |u x| * |A x v|) *
        Real.exp (η * ∑ j, d o (v j)) := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun x => u x * A x v) s
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_congr rfl fun v _ => by ring

theorem wickEval_sum {I U : Type} [Fintype I] {m : ℕ}
    (s : Finset U) (u : U → ℝ) (A : U → (Fin m → I) → ℝ) (z : I → ℝ) :
    spinWickEval (fun v => ∑ x ∈ s, u x * A x v) z =
      ∑ x ∈ s, u x * spinWickEval (A x) z := by
  unfold spinWickEval
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_congr rfl fun v _ => by ring

/-- One polynomial represents a finite signed combination of harmonic jets.
Its exponential coefficient budget gains the absolute signed mass plus the
maximum weighted row difference, even when the coefficient representations
of a reference row chosen in different pairs are different. -/
theorem harmonic_jet_combination (n l m : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l) (hm : m ≤ 4)
    (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ η' C : ℝ, 0 < η' ∧ 0 < C ∧
      ∀ {X U : Type} [Fintype X] (s : Finset U) (u : U → ℝ)
        (δ : ℝ) (hδ : 0 ≤ δ) (d : X → X → ℝ) (o : X) (e : Sph n) (σ : ℝ),
        0 < σ → (∀ x, 0 ≤ d o x) →
        (∑ x ∈ s, |u x|) ≤ 1 → |∑ x ∈ s, u x| ≤ δ →
        ∀ p : U → X → ℝ,
          (∀ x ∈ s, (∑ y, p x y) = 1 ∧
            (∑ y, Real.exp (η * d o y) * |p x y|) ≤ K) →
          (∀ x ∈ s, ∀ y ∈ s,
            (∑ v, Real.exp (η * d o v) * |p x v - p y v|) ≤ δ) →
        ∀ j : Fin l → Fin n, ∃ A : (Fin m → X × Fin n) → ℝ,
          (∀ z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
            spinWickEval A z = ∑ x ∈ s, u x * spinHarmonicJet e σ (p x) m z j) ∧
          spinWickAnchor (fun v w : X × Fin n => d v.1 w.1) η' (o, (⟨0, by omega⟩ : Fin n)) A ≤
            C * δ := by
  classical
  obtain ⟨η', C, hη', hC, H⟩ := SpinHarmonicJetRows.proof n l m hn hl hm η K hη hK
  refine ⟨η', 2*C, hη', by positivity, ?_⟩
  intro X U _ s u δ hδ d o e σ hσ hd hu hmass p hp hpair j
  by_cases hs : s.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hs
    obtain ⟨A₀, _, hA₀, hA₀b, _⟩ := H d o e σ hσ hd (p x₀) (p x₀)
      (hp x₀ hx₀).1 (hp x₀ hx₀).1 (hp x₀ hx₀).2 (hp x₀ hx₀).2 j
    have hsPair (x : s) := H d o e σ hσ hd (p x) (p x₀)
      (hp x x.property).1 (hp x₀ hx₀).1 (hp x x.property).2 (hp x₀ hx₀).2 j
    choose A B hAB _ hdiff using hsPair
    let D : s → (Fin m → X × Fin n) → ℝ := fun x v => A x v - B x v
    let a := ∑ x ∈ s, u x
    let Ds := fun v => ∑ x : s, u x * D x v
    let coef := fun v => a * A₀ v + Ds v
    let dist := fun v w : X × Fin n => d v.1 w.1
    let o' : X × Fin n := (o, ⟨0, by omega⟩)
    have hD (x : s) :
        spinWickAnchor dist η' o' (D x) ≤ C * δ :=
      (hdiff x).trans (mul_le_mul_of_nonneg_left (hpair x x.property x₀ hx₀) hC.le)
    have hDs : spinWickAnchor dist η' o' Ds ≤ C * δ := by
      refine (wickAnchor_sum_le Finset.univ (fun x : s => u x) dist η' o' D).trans ?_
      calc
        _ ≤ ∑ x : s, |u x| * (C*δ) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hD x) (abs_nonneg _)
        _ = (∑ x : s, |u x|) * (C*δ) := (Finset.sum_mul _ _ _).symm
        _ ≤ C*δ := by
          have h : (∑ x : s, |u x|) ≤ 1 := by
            rw [← Finset.sum_subtype s (fun _ => Iff.rfl) (fun x => |u x|)]
            exact hu
          exact mul_le_of_le_one_left (by positivity) h
    refine ⟨coef, ?_, ?_⟩
    · intro z hz
      have hEval (x : s) : spinWickEval (D x) z =
          spinHarmonicJet e σ (p x) m z j - spinHarmonicJet e σ (p x₀) m z j := by
        unfold spinWickEval D
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← spinWickEval, ← spinWickEval, (hAB x z hz).1, (hAB x z hz).2]
      have he : spinWickEval coef z = a * spinWickEval A₀ z + spinWickEval Ds z := by
        unfold spinWickEval coef
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [he, (hA₀ z hz).1]
      change _ + spinWickEval (fun v => ∑ x : s, u x * D x v) z = _
      rw [wickEval_sum]
      simp_rw [hEval]
      rw [← Finset.sum_subtype s (fun _ => Iff.rfl)
        (fun x => u x * (spinHarmonicJet e σ (p x) m z j -
          spinHarmonicJet e σ (p x₀) m z j))]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, a]
      ring
    · change spinWickAnchor dist η' o' coef ≤ _
      unfold spinWickAnchor coef
      calc
        _ ≤ ∑ v, (|a| * |A₀ v| + |Ds v|) * Real.exp (η' * ∑ i, dist o' (v i)) := by
          apply Finset.sum_le_sum
          intro v _
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          simpa only [abs_mul] using abs_add_le (a * A₀ v) (Ds v)
        _ = |a| * spinWickAnchor dist η' o' A₀ + spinWickAnchor dist η' o' Ds := by
          simp only [spinWickAnchor, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        _ ≤ _ := by
          have H₀ : spinWickAnchor dist η' o' A₀ ≤ C := hA₀b
          have H₁ := mul_le_mul hmass H₀ (Finset.sum_nonneg fun _ _ => by positivity) hδ
          linarith only [H₁, hDs]
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro z _
      simp [spinWickEval, he]
    · simp [spinWickAnchor]
      positivity

/-- Both common-centre coefficient budgets contribute one defect factor to
the connected covariance and the connected insertion (L3727). -/
theorem common_wick_moment (m₁ m₂ m₃ k : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (d : I → I → ℝ),
      (∀ i j, 0 ≤ d i j ∧ d i j = d j i) → (∀ i, d i i = 0) →
      (∀ i j t, d i t ≤ d i j + d j t) →
      ∀ (o : I) (P : Matrix I I ℝ) (u : I → ℝ) (M : ℝ),
        P.PosSemidef → 1 ≤ M →
        (∀ i, ∑ j, Real.exp (η*d i j)*|P i j| ≤ K) →
        (∀ i, |u i| ≤ M*(1+d o i)^k) →
        ∀ (A : (Fin m₁ → I) → ℝ) (B : (Fin m₂ → I) → ℝ)
          (D : (Fin m₃ → I) → ℝ) (δ N₁ N₂ Q : ℝ),
        0 ≤ δ → 0 ≤ N₁ → 0 ≤ N₂ → 0 ≤ Q →
        spinWickAnchor d η o A ≤ N₁*δ → spinWickAnchor d η o B ≤ N₂*δ →
        (∀ i, spinWickIncident d η i D ≤ Q) →
        let μ := Bg.gaussianCoords u P
        let f := spinWickEval A
        let g := spinWickEval B
        let h := spinWickEval D
        |spinWickMoment μ f g none| ≤ C*N₁*N₂*δ^2*M^(m₁+m₂) ∧
          |spinWickMoment μ f g (some h)| ≤ C*N₁*N₂*Q*δ^2*M^(m₁+m₂+m₃) := by
  obtain ⟨c,C,_,hC,H⟩ := SpinConnectedPairings.proof m₁ m₂ m₃ k η K hη hK
  refine ⟨C,hC,?_⟩
  intro I _ _ d hd hself htri o P u M hP hM hrow hmean A B D δ N₁ N₂ Q hδ hN₁ hN₂ hQ
    hA hB hD μ f g h
  obtain ⟨h₁,h₂,_⟩ := H d hd hself htri o o P u M hP hM hrow hmean A B D Q hQ hD
  simp only [hself, mul_zero, Real.exp_zero, mul_one] at h₁ h₂
  have ha : 0 ≤ spinWickAnchor d η o A := by unfold spinWickAnchor; positivity
  have hb : 0 ≤ spinWickAnchor d η o B := by unfold spinWickAnchor; positivity
  have hprod := mul_le_mul hA hB hb (by positivity : 0 ≤ N₁*δ)
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · calc
      _ = C*(spinWickAnchor d η o A * spinWickAnchor d η o B)*M^(m₁+m₂) := by ring
      _ ≤ C*((N₁*δ)*(N₂*δ))*M^(m₁+m₂) := by gcongr
      _ = _ := by ring
  · calc
      _ = C*(spinWickAnchor d η o A * spinWickAnchor d η o B)*Q*M^(m₁+m₂+m₃) := by ring
      _ ≤ C*((N₁*δ)*(N₂*δ))*Q*M^(m₁+m₂+m₃) := by gcongr
      _ = _ := by ring

end SigmaModel.SpinSameAncestor
