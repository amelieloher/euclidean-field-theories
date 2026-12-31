module

public import KPZ.Proofs.Sec06.Expansion.AnnularTrialComparison
import Mathlib.Data.Finset.Max

/-! Uniformity over the finite range of positions and insertion degrees
needed in Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

public theorem TrialRowsClose.mono {n q : ℕ} {T : ℝ} {l L : ℝ≥0∞}
    {F G : ((Fin n → Plane) → ℝ) → (Fin (n+2*q) → Plane) → ℝ} {C C' ε ε' : ℝ}
    (h : TrialRowsClose T l L F G C ε) (hC : C ≤ C') (hC' : 0 ≤ C')
    (hε₀ : 0 ≤ ε) (hε : ε ≤ ε') : TrialRowsClose T l L F G C' ε' := by
  intro f g hf hg hp hq U hU hbf hbg
  obtain ⟨hb,hD⟩ := h hf hg hp hq U hU hbf hbg
  constructor
  · intro X
    exact ⟨(hb X).1.trans (mul_le_mul_of_nonneg_right hC hU.le),
      (hb X).2.trans (mul_le_mul_of_nonneg_right hC hU.le)⟩
  · exact hD.trans (mul_le_mul hC (add_le_add_right (mul_le_mul_of_nonneg_left hε hU.le) _)
      (add_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (mul_nonneg hU.le hε₀)) hC')

/-- Compare the normalized recursions using constants independent of both
the number of positions and the number of insertions in their finite ranges. -/
public theorem uniformAnnularTrialRowsClose (η : Mollifier) (mmax bmax K : ℕ) :
    ∃ γ A₀ C : ℝ, 0 < γ ∧ 1 ≤ A₀ ∧ 1 ≤ C ∧
      ∀ {m q : ℕ}, m ≤ mmax → q ≤ K →
      ∀ {l L : ℝ≥0∞}, 1 ≤ l → l < ⊤ → 1 ≤ L → L < ⊤ →
      Real.sqrt 2 ≤ min l.toReal L.toReal →
      ∀ {d e : ℝ}, 0 < d → d ≤ 1 → 0 < e → e ≤ 1 →
      ∀ {N : ℕ} (α : ℕ → ℝ) (αmax : ℝ),
      (∀ j, 3 ≤ α j) → 0 ≤ αmax → 1 ≤ N → (∀ j < q, α j ≤ αmax) →
      (∀ j < q, 2*d ≤ Real.exp (-(α j*N))) → (∀ j < q, 2*e ≤ Real.exp (-(α j*N))) →
      ∀ {T : ℝ}, T ∈ Icc 0 1 → ∀ b ≤ bmax,
      let D (j : ℕ) := Real.exp (-(α j*N))
      TrialRowsClose (n := m) (q := q) T l L
        (fun f Z => profileTrialTest η d l 1 D f q T b Z)
        (fun f Z => profileTrialTest η e L 1 D f q T b Z)
        (C * (A₀ * Real.exp (2*αmax*N))^q)
        (Real.exp (-γ*(min l.toReal L.toReal)^2)) := by
  classical
  have hex (m : Fin (mmax+1)) := annularTrialRowsClose η m.val bmax
  choose c A hc hA hRows using hex
  choose M hM hMain using hRows
  obtain ⟨m₁,_,hm₁⟩ := Finset.exists_max_image Finset.univ (fun j => -c j) Finset.univ_nonempty
  obtain ⟨m₂,_,hm₂⟩ := Finset.exists_max_image Finset.univ A Finset.univ_nonempty
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin (mmax+1) × Fin (K+1) => M p.1 p.2.val) Finset.univ_nonempty
  refine ⟨c m₁,A m₂,M p.1 p.2.val,hc m₁,hA m₂,hM p.1 p.2.val,?_⟩
  intro m q hm hq l L hl hlt hL hLt hscale d e hd hd₁ he he₁ N α αmax hα hαmax hN hmax hdA heA T hT b hb D
  let i : Fin (mmax+1) := ⟨m,by omega⟩
  let j : Fin (K+1) := ⟨q,by omega⟩
  have h : TrialRowsClose (n := m) (q := q) T l L
      (fun f Z => profileTrialTest η d l 1 D f q T b Z)
      (fun f Z => profileTrialTest η e L 1 D f q T b Z)
      (M i q * (A i * Real.exp (2*αmax*N))^q)
      (Real.exp (-c i*(min l.toReal L.toReal)^2)) :=
    hMain i q hl hlt hL hLt hscale hd hd₁ he he₁ α αmax hα hαmax hN hmax hdA heA hT b hb
  have hA' := hm₂ i (Finset.mem_univ _)
  have hc' := hm₁ i (Finset.mem_univ _)
  have hM' := hp (i,j) (Finset.mem_univ _)
  have hec : Real.exp (-c i * (min l.toReal L.toReal)^2) ≤
      Real.exp (-c m₁ * (min l.toReal L.toReal)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))
  have hA₁ : 0 ≤ A i := zero_le_one.trans (hA i)
  have hA₂ : 0 ≤ A m₂ := zero_le_one.trans (hA m₂)
  have hM₀ : 0 ≤ M p.1 p.2.val := zero_le_one.trans (hM p.1 p.2.val)
  have hInc : M i q * (A i * Real.exp (2*αmax*N))^q ≤
      M p.1 p.2.val * (A m₂ * Real.exp (2*αmax*N))^q :=
    mul_le_mul hM' (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hA' (Real.exp_pos _).le) _) (by positivity) (by linarith only [hM p.1 p.2.val])
  intro f g hf hg hfp hgp U hU hbf hbg
  exact h.mono hInc (by positivity) (by positivity) hec hf hg hfp hgp U hU hbf hbg

end KPZ.Expansion
