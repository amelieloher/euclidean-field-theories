module

public import YMFlow.M2.Proofs.OnEvent.EvStep

/-!
# OnEvent: the derivatives of `H_{m+1}` in the norm of the event, the result (09:336-356)

On the event the derivatives of `B ↦ H_{m+1}(exp(sB))` differ from those of the Gaussian step by a function whose
norm on `𝒰` is at most `β_m^{-v+ε}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow YMFlow.M2 YMFlow.Lib.Poly
open scoped ENNReal

/-- The norm of a power. -/
theorem normPU_pow {X : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : k ≠ 0)
    {f : X → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : normPU P 𝒰 (k * p) f ≤ ENNReal.ofReal b) :
    normPU P 𝒰 p (fun V => f V ^ k) ≤ ENNReal.ofReal (b ^ k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have e : normPU P 𝒰 p (fun V => f V ^ k) = normPU P 𝒰 (k * p) f ^ k := by
    unfold normPU
    have h1 : ∀ V, ‖f V ^ k‖ₑ ^ p = ‖f V‖ₑ ^ (k * p) := fun V => by
      rw [enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [h1]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    field_simp
  rw [e, ENNReal.ofReal_pow hb]
  exact pow_le_pow_left' h k

/-- A function with a small norm which dominates the errors, whose factors are functions with bounded norms. -/
theorem good_pow {X : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} (h𝒰 : MeasurableSet 𝒰)
    (h0 : P 𝒰 ≠ 0) (hTo : P 𝒰 ≠ ∞) {p : ℝ} (hp : 1 ≤ p) {T H : X → ℝ} {a t h e k w Z : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hk : 0 ≤ k) (hw : 0 < w) (mT : AEMeasurable T (P.restrict 𝒰))
    (mH : AEMeasurable H (P.restrict 𝒰)) (nT : normPU P 𝒰 ((4 : ℕ) * p) T ≤ ENNReal.ofReal t)
    (nH : normPU P 𝒰 ((2 : ℕ) * p) H ≤ ENNReal.ofReal h) (hZ : (e + k * w / 2) * (a + t) ^ 4 + k / (2 * w) * h ^ 2 ≤ Z) :
    ∃ G : X → ℝ, AEMeasurable G (P.restrict 𝒰) ∧
      (∀ V, e * (a + |T V|) ^ 4 + k * ((a + |T V|) ^ 2 * |H V|) ≤ G V) ∧ normPU P 𝒰 p G ≤ ENNReal.ofReal Z := by
  have mP : AEMeasurable (fun V => (a + |T V|) ^ 4) (P.restrict 𝒰) := (aemeasurable_const.add mT.norm).pow_const 4
  have mH2 : AEMeasurable (fun V => H V ^ 2) (P.restrict 𝒰) := mH.pow_const 2
  refine ⟨fun V => (e + k * w / 2) * (a + |T V|) ^ 4 + k / (2 * w) * H V ^ 2,
    (mP.const_mul _).add (mH2.const_mul _), fun V => ?_, ?_⟩
  · have h1 : (a + |T V|) ^ 2 * |H V| ≤ w / 2 * (a + |T V|) ^ 4 + 1 / (2 * w) * H V ^ 2 := by
      have h2 := sq_nonneg (w * (a + |T V|) ^ 2 - |H V|)
      rw [← sq_abs (H V)]
      have h3 : w / 2 * (a + |T V|) ^ 4 + 1 / (2 * w) * |H V| ^ 2 - (a + |T V|) ^ 2 * |H V| =
          1 / (2 * w) * (w * (a + |T V|) ^ 2 - |H V|) ^ 2 := by field_simp; ring
      have h4 : 0 ≤ 1 / (2 * w) * (w * (a + |T V|) ^ 2 - |H V|) ^ 2 := by positivity
      linarith
    calc _ ≤ e * (a + |T V|) ^ 4 + k * (w / 2 * (a + |T V|) ^ 4 + 1 / (2 * w) * H V ^ 2) := by gcongr
      _ = _ := by ring
  · have n1 : normPU P 𝒰 ((4 : ℕ) * p) (fun V => a + |T V|) ≤ ENNReal.ofReal (a + t) := by
      have := normPU_dom h𝒰 h0 hTo (p := (4 : ℕ) * p) (by push_cast; linarith) (Finset.univ : Finset Unit) (Φ := fun _ => T)
        (k := fun _ => 1) (b := fun _ => t) ha (fun _ _ => zero_le_one) (fun _ _ => ht) (fun _ _ => mT) (fun _ _ => nT)
        (Ψ := fun V => a + |T V|) fun V _ => by rw [abs_of_nonneg (by positivity)]; simp
      simpa using this
    have n2 := normPU_pow (by linarith) four_ne_zero (by positivity) n1
    have n3 := normPU_pow (by linarith) two_ne_zero hh nH
    refine (normPU_dom h𝒰 h0 hTo hp (Finset.univ : Finset Bool) (Φ := fun i => if i then fun V => (a + |T V|) ^ 4 else
      fun V => H V ^ 2) (k := fun i => if i then e + k * w / 2 else k / (2 * w)) (b := fun i => if i then (a + t) ^ 4 else
      h ^ 2) (A := 0) le_rfl (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) fun V _ => ?_).trans
      (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hZ))
    · cases i <;> simp <;> positivity
    · cases i <;> simp <;> positivity
    · cases i <;> simp [mP, mH2]
    · cases i
      · simpa using n3
      · simpa using n2
    · simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, zero_add]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity : 0 ≤ (a + |T V|) ^ 4),
        abs_of_nonneg (by positivity : 0 ≤ H V ^ 2)]
    · simp

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem radS_le_pow {ρ : ℝ} (hρ : 1 ≤ ρ) {k : ℕ} (hk : k ≠ 0) : ρ ≤ ρ ^ k := le_self_pow₀ hρ hk

/-- The links of `L` give admissible centres. -/
theorem admissible_list {L : ℕ+} {o : Pt (Torus L)} {R : ℕ} {α : ℝ} {Ls : List (Cs L N)} (hL : Ls ≠ [])
    (hL3 : Ls.length ≤ 3) (h : ∀ b ∈ Ls, InCubeT o R b.1.1 ∧ (pdist b.1.1 o : ℝ) ≤ Real.log α ^ 4) :
    AdmissibleCentres o R α (Ls.map fun b => b.1.1).toFinset := by
  refine ⟨?_, (List.toFinset_card_le _).trans (by simpa using hL3), fun y hy => ?_⟩
  · obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
    exact ⟨b.1.1, by simp⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact h b hb

theorem event_ne_zero {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}
    (S : EventSetting F m hm1 c₁ χ₀ D) : F.law (m + 1) hm1 S.𝒰 ≠ 0 ∧ F.law (m + 1) hm1 S.𝒰 ≠ ∞ := by
  have h := lt_of_lt_of_le (Real.exp_pos _) S.prob
  exact ⟨fun h0 => by rw [h0] at h; simp at h, fun h0 => by rw [h0] at h; simp at h⟩

/-- The deterministic error terms. -/
def errA (n : ℕ) (s P E δ : ℝ) : ℝ :=
  100 * (((n : ℝ) + 1) ^ 2 * P + 1) ^ 2 * (E + s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * P) + δ ^ 2 +
    s * (((n : ℝ) + 1) ^ 2 * P) * δ + s * δ) + s ^ (n + 1) * (7 * (((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * P) ^ 3))

theorem errA_nonneg {n : ℕ} {s P E δ : ℝ} (hs : 0 ≤ s) (hP : 0 ≤ P) (hE : 0 ≤ E) (hδ : 0 ≤ δ) : 0 ≤ errA n s P E δ := by
  unfold errA; positivity

/-- The factor in front of the functions. -/
def facA (n : ℕ) (P : ℝ) : ℝ := 100 * (((n : ℝ) + 1) ^ 2 * P + 1) ^ 2

theorem facA_nonneg (n : ℕ) (P : ℝ) : 0 ≤ facA n P := by unfold facA; positivity

theorem facA_le (n : ℕ) {P : ℝ} (hP : 1 ≤ P) : facA n P ≤ facA n 1 * P ^ 2 := by
  unfold facA
  have h : ((n : ℝ) + 1) ^ 2 * P + 1 ≤ (((n : ℝ) + 1) ^ 2 * 1 + 1) * P := by nlinarith
  calc _ ≤ 100 * ((((n : ℝ) + 1) ^ 2 * 1 + 1) * P) ^ 2 := by gcongr
    _ = _ := by ring

theorem errA_le {n : ℕ} {s P E δ : ℝ} (hs : 0 ≤ s) (hP : 1 ≤ P) (hE : 0 ≤ E) (hδ : 0 ≤ δ) :
    errA n s P E δ ≤ errA n s 1 E δ * P ^ 4 := by
  have h1 := facA_le n hP
  unfold facA at h1
  have hP0 : 0 ≤ P := by linarith
  have h2 : E + s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * P) + δ ^ 2 + s * (((n : ℝ) + 1) ^ 2 * P) * δ + s * δ ≤
      (E + s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * 1) + δ ^ 2 + s * (((n : ℝ) + 1) ^ 2 * 1) * δ + s * δ) * P := by
    have a1 : E ≤ E * P := le_mul_of_one_le_right hE hP
    have a2 : δ ^ 2 ≤ δ ^ 2 * P := le_mul_of_one_le_right (by positivity) hP
    have a3 : s * δ ≤ s * δ * P := le_mul_of_one_le_right (by positivity) hP
    linarith
  have h3 : P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
  unfold errA
  calc _ ≤ 100 * (((n : ℝ) + 1) ^ 2 * 1 + 1) ^ 2 * P ^ 2 * ((E + s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * 1) + δ ^ 2 +
        s * (((n : ℝ) + 1) ^ 2 * 1) * δ + s * δ) * P) + s ^ (n + 1) * (7 * (((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * 1) ^ 3)) *
          P ^ 3 := by
        refine add_le_add (mul_le_mul h1 h2 (by positivity) (by positivity)) (le_of_eq (by ring))
    _ = (100 * (((n : ℝ) + 1) ^ 2 * 1 + 1) ^ 2 * (E + s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * 1) + δ ^ 2 +
        s * (((n : ℝ) + 1) ^ 2 * 1) * δ + s * δ) + s ^ (n + 1) * (7 * (((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * 1) ^ 3))) *
          P ^ 3 := by ring
    _ ≤ _ := by gcongr

/-- The deterministic part of the bound of the polynomials. -/
def bigP (n : ℕ) (M ρ : ℝ) : ℝ := ((n : ℝ) + 1) * (M * ρ ^ (3 * (n + 2))) + 2

/-- The numbers above a threshold. -/
theorem ev_num (n : ℕ) {u η r M Q Cc R₁ : ℝ} (hu : 1 / 2 ≤ u) (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hr : 0 < r)
    (hM1 : 1 ≤ M) (hQ1 : 1 ≤ Q) (hCc : 0 ≤ Cc) (hR1 : 1 ≤ R₁) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ Ct : ℝ, 3 ≤ Ct ∧ ∀ β s ρ : ℝ, Ct ≤ β → s = β ^ (-(1 / 2 : ℝ)) → 1 ≤ ρ →
      ρ ^ (3 * (n + 2)) ≤ R₁ * β ^ η →
      1 ≤ Real.log β ∧ (s * ρ < r ∧ s * ρ ≤ 1) ∧
      (M * ρ ^ (3 * (n + 2)) * s ^ (n + 1) ≤ κ * β ^ η * s ^ (n + 1) ∧ M * ρ ^ (3 * (n + 2)) * s ^ (n + 1) ≤ 1) ∧
      (((n : ℝ) + 1) * (Q * (Cc * β ^ (-u + η))) ≤ κ * β ^ (-u + η) ∧ ((n : ℝ) + 1) * (Q * (Cc * β ^ (-u + η))) ≤ 1) ∧
      1 ≤ bigP n M ρ ∧ bigP n M ρ ≤ κ * β ^ η := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hMR : M * R₁ ≤ ((n : ℝ) + 1) * (M * R₁) := le_mul_of_one_le_left (by positivity) hn
  have k2 : 0 ≤ ((n : ℝ) + 1) * (Q * Cc) := by positivity
  have k3 : 0 ≤ ((n : ℝ) + 1) * (M * R₁) := by positivity
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = ((n : ℝ) + 1) * (M * R₁) + 2 + ((n : ℝ) + 1) * (Q * Cc) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by rw [hκd]; linarith
  have hκ2 : M * R₁ ≤ κ := by rw [hκd]; linarith
  have hκ3 : R₁ ≤ κ := (le_mul_of_one_le_left (by linarith) hM1).trans hκ2
  obtain ⟨Ct, hCt3, hCt⟩ := thresholds (κ := κ) (t := min r 1) (by linarith) (lt_min hr one_pos)
  refine ⟨κ, hκ1, Ct, hCt3, fun β s ρ hβ hsβ hρ1 r1 => ?_⟩
  have hβ0 : 0 < β := by linarith
  obtain ⟨hl, hth⟩ := hCt β hβ
  have hs : 0 < s := by rw [hsβ]; exact Real.rpow_pos_of_pos hβ0 _
  have hs1 : s ≤ 1 := by rw [hsβ]; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hXs : β ^ η * s = β ^ (η - 1 / 2) := by rw [hsβ, ← Real.rpow_add hβ0]; congr 1
  have hsm : κ * β ^ (η - 1 / 2) < min r 1 := hth _ (by linarith)
  have hXp : 0 < β ^ η := Real.rpow_pos_of_pos hβ0 _
  have hX1 : 1 ≤ β ^ η := Real.one_le_rpow (by linarith) hη.le
  have hsρ : s * ρ ≤ κ * β ^ (η - 1 / 2) := by
    rw [← hXs]
    calc s * ρ ≤ s * (R₁ * β ^ η) := by
          gcongr; exact (radS_le_pow hρ1 (by omega)).trans r1
      _ ≤ s * (κ * β ^ η) := by gcongr
      _ = _ := by ring
  have hsn : s ^ (n + 1) ≤ s := by rw [pow_succ]; exact mul_le_of_le_one_left hs.le (pow_le_one₀ hs.le hs1)
  have hE : M * ρ ^ (3 * (n + 2)) * s ^ (n + 1) ≤ κ * β ^ η * s ^ (n + 1) := by
    calc _ ≤ M * (R₁ * β ^ η) * s ^ (n + 1) := by gcongr
      _ = M * R₁ * β ^ η * s ^ (n + 1) := by ring
      _ ≤ _ := by gcongr
  have hδ : ((n : ℝ) + 1) * (Q * (Cc * β ^ (-u + η))) ≤ κ * β ^ (-u + η) := by
    calc _ = ((n : ℝ) + 1) * (Q * Cc) * β ^ (-u + η) := by ring
      _ ≤ _ := by gcongr; rw [hκd]; linarith
  refine ⟨hl, ⟨hsρ.trans_lt (hsm.trans_le (min_le_left _ _)), (hsρ.trans hsm.le).trans (min_le_right _ _)⟩, ⟨hE, ?_⟩,
    ⟨hδ, hδ.trans (((hth _ (by linarith)).le).trans (min_le_right _ _))⟩, ?_, ?_⟩
  · refine hE.trans ?_
    calc κ * β ^ η * s ^ (n + 1) ≤ κ * β ^ η * s := by gcongr
      _ = κ * β ^ (η - 1 / 2) := by rw [mul_assoc, hXs]
      _ ≤ 1 := (hsm.le).trans (min_le_right _ _)
  · unfold bigP
    have h1 : 0 ≤ ((n : ℝ) + 1) * (M * ρ ^ (3 * (n + 2))) := by positivity
    linarith
  · unfold bigP
    calc _ ≤ ((n : ℝ) + 1) * (M * (R₁ * β ^ η)) + 2 * β ^ η := by gcongr; linarith
      _ = (((n : ℝ) + 1) * (M * R₁) + 2) * β ^ η := by ring
      _ ≤ _ := by gcongr; rw [hκd]; linarith

end YMFlow.M2.Proofs.OnEvent
