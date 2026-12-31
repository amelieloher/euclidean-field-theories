module

public import YMFlow.M3.Proofs.Ends.SplitC

/-!
# l.ends, helper: the error of the splitting

B:607-612: every term of `err` contains a line with exponential decay and the weight minus one, which is small where the two vertices are
close. The bound is linear in the size of the weight minus one and quadratic in the amplitude of the line `r`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ}
variable {V : (Fin 3 → S × LieIdx N) → T3} {γ g : (Fin 2 → S × LieIdx N) → T3}

theorem n3_smul_le {a b : ℝ} (h : |a| ≤ b) {x : T3} {B : ℝ} (hx : n3 x ≤ B) : n3 (a • x) ≤ b * B := by
  rw [n3_smul]; exact mul_le_mul h hx (n3_nonneg _) ((abs_nonneg a).trans h)

/-- A cubic graph with a gapped first line and the weight minus one. -/
private theorem cub_err (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (K L : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (a b : (Fin 2 → S × LieIdx N) → T3) (A A' ρ : ℝ) (ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ), 0 ≤ A → 0 ≤ A' → 0 ≤ ρ → Gb dS K A a → Gb dS K A' b →
      (∀ z : Fin 3 ⊕ Fin 3 → S × LieIdx N, |ψ (fun r => (z r).1) - 1| ≤ ρ * wg dS z ^ L) →
        n3 (cub cp V (fun s => ψ s - 1) ![g, a, b]) ≤ ρ * (A * A') * B := by
  obtain ⟨c, hc, K₀, A₀, hA₀, h₀⟩ := vvg_fe hV hg
  obtain ⟨B, hB, h⟩ := fd_cs N hS.ok hS.fc hS.cell hc (K₀ + 2 * K + 2 * K + L) (.inl 0 : Fin 3 ⊕ Fin 3)
  refine ⟨A₀ * B, mul_nonneg hA₀ hB, fun a b A A' ρ ψ hA hA' hρ ha hb hψ => ?_⟩
  have lb : ∀ {G : (Fin 2 → S × LieIdx N) → T3} {A : ℝ}, 0 ≤ A → Gb dS K A G → ∀ i : Fin 3,
      Gb dS (2 * K) A fun z : Fin 3 ⊕ Fin 3 → S × LieIdx N => G ![z (.inl i), z (.inr i)] := fun {G A} hA h i z => by
    have e : (fun r => z ((![.inl i, .inr i] : Fin 2 → Fin 3 ⊕ Fin 3) r)) = ![z (.inl i), z (.inr i)] := by funext r; fin_cases r <;> rfl
    have h1 := h.pull hA (![.inl i, .inr i] : Fin 2 → Fin 3 ⊕ Fin 3) z
    exact (congrArg (fun y => n3 (G y)) e).symm.trans_le h1
  have h1 := ((h₀.mul (lb hA ha 1) hA₀).mul (lb hA' hb 2) (mul_nonneg hA₀ hA)).smul (w := fun z => ψ (fun r => (z r).1) - 1) hρ hψ
  refine (h (A₀ * A * A' * ρ) _ (by positivity) ?_).trans (le_of_eq (by ring))
  intro z r s
  refine (le_of_eq (congrArg n3 (congrArg (fun y : T3 => (ψ (fun r => (z r).1) - 1) • y) ?_))).trans (h1 z r s)
  rw [L3_eq, cons3_0, cons3_1, cons3_2]
  ring

private theorem wqd_err (hS : StOk N dS cp) (hV : Vx X dS γ) (K L : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (a : (Fin 2 → S × LieIdx N) → T3) (A ρ : ℝ) (ψ : (Fin 2 → S) → ℝ), 0 ≤ A → 0 ≤ ρ → Gb dS K A a →
      (∀ z : Fin 2 → S × LieIdx N, |ψ (fun r => (z r).1) - 1| ≤ ρ * wg dS z ^ L) → n3 (wqd cp (fun s => ψ s - 1) γ a) ≤ ρ * A * B := by
  obtain ⟨c, hc, K₀, A₀, hA₀, h₀⟩ := hV.fd
  obtain ⟨B, hB, h⟩ := fd_cs N hS.ok hS.fc hS.cell hc (K₀ + K + L) (0 : Fin 2)
  refine ⟨A₀ * B, mul_nonneg hA₀ hB, fun a A ρ ψ hA hρ ha hψ => ?_⟩
  have h1 := (h₀.mul ha hA₀).smul (w := fun z => ψ (fun r => (z r).1) - 1) hρ hψ
  exact (h (A₀ * A * ρ) _ (by positivity) h1).trans (le_of_eq (by ring))

/-- **The bound of the error.** -/
theorem err_le (hS : StOk N dS cp) (hV : Vx X dS V) (hγ : Vx X dS γ) (hg : Vx X dS g) (K L : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (r : (Fin 2 → S × LieIdx N) → T3) (A ρ : ℝ) (ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ) (ψ₂ : (Fin 2 → S) → ℝ), 1 ≤ A → 0 ≤ ρ → Gb dS K A r →
      (∀ z : Fin 3 ⊕ Fin 3 → S × LieIdx N, |ψ (fun r => (z r).1) - 1| ≤ ρ * wg dS z ^ L) →
      (∀ z : Fin 2 → S × LieIdx N, |ψ₂ (fun r => (z r).1) - 1| ≤ ρ * wg dS z ^ L) → n3 (err cp V γ g ψ ψ₂ r) ≤ ρ * A ^ 2 * B := by
  obtain ⟨K₁, A₁, hA₁, hg₁⟩ := hg.tp.gb
  obtain ⟨B, hB, h⟩ := cub_err hS hV hg (max K K₁) L
  obtain ⟨B', hB', h'⟩ := wqd_err hS hγ (max K K₁) L
  refine ⟨(1 + A₁) * B' + B + A₁ * B + A₁ * A₁ * B, by positivity, fun r A ρ ψ ψ₂ hA hρ hr hψ hψ₂ => ?_⟩
  have A0 : 0 ≤ A := zero_le_one.trans hA
  have r1 := hr.weak A0 (le_max_left K K₁) le_rfl
  have g1 := hg₁.weak hA₁ (le_max_right K K₁) le_rfl
  have e1 := h' _ _ ρ ψ₂ (add_nonneg A0 hA₁) hρ (r1.add g1) hψ₂
  have e2 := h r r A A ρ ψ A0 A0 hρ r1 r1 hψ
  have e3 := h r g A A₁ ρ ψ A0 hA₁ hρ r1 g1 hψ
  have e4 := h g g A₁ A₁ ρ ψ hA₁ hA₁ hρ g1 g1 hψ
  have q : ∀ {a : ℝ} {x : T3} {B : ℝ}, |a| ≤ 1 → n3 x ≤ B → n3 (a • x) ≤ B := fun ha hx => by
    have := n3_smul_le ha hx; rwa [one_mul] at this
  unfold err
  have f1 := q (a := 1 / 2) (by norm_num [abs_le]) e1
  have f2 := q (a := -(1 / 4)) (by norm_num [abs_le]) e2
  have f3 := q (a := -(1 / 4)) (by norm_num [abs_le]) e3
  have f4 := q (a := -(1 / 12)) (by norm_num [abs_le]) e4
  refine (n3_add_le _ _).trans ((add_le_add ((n3_add_le _ _).trans (add_le_add ((n3_add_le _ _).trans (add_le_add f1 f2)) f3)) f4).trans ?_)
  have hAA : A ≤ A ^ 2 := by nlinarith
  have h1A : 1 ≤ A ^ 2 := by nlinarith
  have p1 : ρ * (A + A₁) * B' ≤ ρ * A ^ 2 * ((1 + A₁) * B') := by
    have : A + A₁ ≤ A ^ 2 * (1 + A₁) := by nlinarith
    calc ρ * (A + A₁) * B' ≤ ρ * (A ^ 2 * (1 + A₁)) * B' := by gcongr
      _ = _ := by ring
  have p3 : ρ * (A * A₁) * B ≤ ρ * A ^ 2 * (A₁ * B) := by
    calc ρ * (A * A₁) * B ≤ ρ * (A ^ 2 * A₁) * B := by gcongr
      _ = _ := by ring
  have p4 : ρ * (A₁ * A₁) * B ≤ ρ * A ^ 2 * (A₁ * A₁ * B) := by
    calc ρ * (A₁ * A₁) * B = ρ * (1 * (A₁ * A₁)) * B := by ring
      _ ≤ ρ * (A ^ 2 * (A₁ * A₁)) * B := by gcongr
      _ = _ := by ring
  calc _ ≤ ρ * A ^ 2 * ((1 + A₁) * B') + ρ * (A * A) * B + ρ * A ^ 2 * (A₁ * B) + ρ * A ^ 2 * (A₁ * A₁ * B) := by gcongr
    _ = _ := by ring

end YMFlow.M3.Proofs.Ends
