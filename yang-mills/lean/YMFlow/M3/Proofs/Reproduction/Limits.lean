module

public import YMFlow.M3.Proofs.Reproduction.Compare
public import YMFlow.M3.Proofs.Reproduction.Homog
public import YMFlow.Lib.Taylor.Taylor30

/-!
# Part (iii): the limits of the derivatives at the flat field (e.reproduction)

On each torus the derivative of order `l` at the flat field of `F_h` is that of the block-average coefficient
`P_j`, `j = l - 2 + 2h` (`Expand.ptor_eq`, `Homog`, `Compare.F_sub_const`); as the side tends to infinity these
converge to the coefficient forms of the block average on `ℤ⁴` (`IsBlockAverage`), which by l.flowseries (iv) are
the forms of `reproducedCoeff`, i.e. `D^lW_{∞,h}(1) + [h ≥ 1] a_{∞,h} D^lW_{∞,0}(1)` (library `partCoeff`, B:53).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace YMFlow.M3.Proofs.Reproduction

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {L : ℕ+}

theorem contDiff_taylorCoeff_ray {γ : Field (Torus L) (Lie N) → ℝ}
    (hγ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun B => taylorCoeff n (fun s : ℝ => γ (s • B))) := by
  have e : (fun B => taylorCoeff n (fun s : ℝ => γ (s • B))) =
      fun B => (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n γ 0 (fun _ => B) :=
    funext fun B => taylorCoeff_slice hγ n B
  rw [e]
  exact contDiff_const.mul ((iteratedFDeriv ℝ n γ 0).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id))

/-- **The derivative of order `l` at `0` of the coefficient `P_j`** is that of `γ_{h₀}`, `j + 2 = l + 2h₀`. -/
theorem dirDeriv_ptor {γ : Fin 4 → Field (Torus L) (Lie N) → ℝ}
    (hγ : ∀ h, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (γ h)) {j l : ℕ} (h₀ : Fin 4)
    (hjl : j + 2 = l + 2 * (h₀ : ℕ)) (hl : 1 ≤ l) (es : Fin l → Link (Torus L)) (Ys : Fin l → Lie N) :
    dirDeriv (fun B => ∑ h : Fin 4, if 2 * (h : ℕ) + 1 ≤ j + 2 then
      taylorCoeff (j + 2 - 2 * h) (fun s : ℝ => γ h (s • B)) else 0) 0 es Ys = dirDeriv (γ h₀) 0 es Ys := by
  rw [YMFlow.Lib.Taylor.dirDeriv_eq_dirLin, YMFlow.Lib.Taylor.dirDeriv_eq_dirLin]
  set Lm := YMFlow.Lib.Taylor.dirLin es Ys
  set v : Fin l → Fin l → ℝ := fun i => Pi.single i 1
  have hterm : ∀ h : Fin 4, ContDiffAt ℝ l (fun t => if 2 * (h : ℕ) + 1 ≤ j + 2 then
      taylorCoeff (j + 2 - 2 * h) (fun s : ℝ => γ h (s • Lm t)) else 0) 0 := by
    intro h
    by_cases hc : 2 * (h : ℕ) + 1 ≤ j + 2
    · simp only [hc, if_true]
      exact (((contDiff_taylorCoeff_ray (hγ h) _).comp Lm.contDiff).of_le
        (by exact_mod_cast le_top)).contDiffAt
    · simp only [hc, if_false]; exact contDiffAt_const
  have hval : ∀ h : Fin 4, iteratedFDeriv ℝ l (fun t => if 2 * (h : ℕ) + 1 ≤ j + 2 then
      taylorCoeff (j + 2 - 2 * h) (fun s : ℝ => γ h (s • Lm t)) else 0) 0 v =
      if h = h₀ then iteratedFDeriv ℝ l (γ h₀ ∘ Lm) 0 v else 0 := by
    intro h
    by_cases hc : 2 * (h : ℕ) + 1 ≤ j + 2
    · simp only [hc, if_true]
      rw [iteratedFDeriv_taylorCoeff (hγ h) _ l Lm v]
      by_cases hh : h = h₀
      · subst hh; rw [if_pos (by omega), if_pos rfl]
      · rw [if_neg hh, if_neg]
        intro he
        exact hh (Fin.ext (by omega))
    · simp only [hc, if_false]
      have hh : h ≠ h₀ := by rintro rfl; omega
      rw [if_neg hh]
      simp
  have e : ((fun B => ∑ h : Fin 4, if 2 * (h : ℕ) + 1 ≤ j + 2 then
      taylorCoeff (j + 2 - 2 * h) (fun s : ℝ => γ h (s • B)) else 0) ∘ Lm) =
      fun t => ∑ h : Fin 4, (fun (h : Fin 4) t => if 2 * (h : ℕ) + 1 ≤ j + 2 then
        taylorCoeff (j + 2 - 2 * h) (fun s : ℝ => γ h (s • Lm t)) else 0) h t := rfl
  rw [e, iteratedFDeriv_fun_sum_apply (fun h _ => hterm h), _root_.sum_apply]
  simp only [hval]
  simp

/-- **The jet combination at weight `j = l - 2 + 2h`**, `h ≤ 2`: `G_{h,l} + [h ≥ 1] a_h G_{0,l}`
(`a^{(h)}_0 = 1`, `a^{(0)}_i = a_i`, `a^{(1)}_1 = 0`). -/
theorem jetComb_eval {q : ℕ} (hq : 2 ≤ q) (a : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c Cj) (h : Fin 3)
    {l : ℕ} (hl : 2 ≤ l) (es : Fin l → Link ℤ) (Ys : Fin l → Lie N) :
    _root_.YMFlow.M2.jetComb q a (actionForms W') (l - 2 + 2 * (h : ℕ)) l es Ys =
      coverForm (W' ⟨h, by omega⟩).a l (by omega) es Ys +
        if h = 0 then 0 else a h * coverForm (W' ⟨0, by omega⟩).a l (by omega) es Ys := by
  have h11 : _root_.YMFlow.M2.coupCoeff q a 1 1 = 0 := by
    simp [_root_.YMFlow.M2.coupCoeff, taylorCoeff]
  have a1 := YMFlow.Lib.Taylor.coupCoeff_zero_left q a 1 le_rfl (by omega)
  have a2 := YMFlow.Lib.Taylor.coupCoeff_zero_left q a 2 (by norm_num) hq
  unfold _root_.YMFlow.M2.jetComb
  rw [if_pos ⟨by omega, by omega, by omega⟩]
  have e : (l - 2 + 2 * (h : ℕ) + 2 - l) / 2 = h := by omega
  simp only [e]
  have hl1 : 1 ≤ l := by omega
  have hq1 : 1 ≤ q := by omega
  fin_cases h <;>
    simp [Finset.sum_range_succ, YMFlow.Lib.Taylor.coupCoeff_zero, actionForms, h11, a1, a2, hl1, hq1, hq]

/-- **Part (iii)**, given on every torus coefficients `γ_h` of the expansion for the actions `W_{∞,0..q}`. -/
theorem part_iii (K : Construction N ε) (hLR : _root_.YMFlow.M2.LaplaceRadius.Stmt N ε K)
    (hFS : _root_.YMFlow.M2.FlowSeries.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : _root_.YMFlow.M2.PertFlow K q)
    (hex : ∀ L : ℕ+, ∃ γ, YMFlow.Lib.Laplace.NiceExp K Fd.Winf L γ)
    (Ls : ℕ → ℕ+) (F : (m : ℕ) → Fin 4 → Field (Torus (Ls m)) (SU N) → ℝ)
    (hLs : Tendsto (fun m => (Ls m : ℕ)) atTop atTop)
    (hF : ∀ m, IsLaplaceCoeffs K (fun h : Fin 3 => Fd.Winf ⟨h, by omega⟩) (Ls m) (F m))
    (h : Fin 3) (l : ℕ) (hl : 2 ≤ l) (hlh : l + 2 * (h : ℕ) ≤ 6) (es : Fin l → Link ℤ)
    (Ys : Fin l → Lie N) :
    Tendsto (fun m => dirDeriv (fun B => F m (Fin.castLE (by omega) h) (expField B)) 0
        (fun r => projLink (Ls m) (es r)) Ys) atTop
      (𝓝 (coverForm (Fd.Winf ⟨h, by omega⟩).a l (by omega) es Ys +
        if h = 0 then 0 else Fd.ainf h * coverForm (Fd.Winf ⟨0, by omega⟩).a l (by omega) es Ys)) := by
  obtain ⟨-, -, -, -, hRep⟩ := (hFS q (by omega) Fd).2.2 Fd.Winf Fd.ainf Fd.isLimit
  obtain ⟨P, ⟨Ptor, hPtor, -, hlim⟩, hPeq⟩ := hRep
  have hval : P (l - 2 + 2 * (h : ℕ)) l es Ys = coverForm (Fd.Winf ⟨h, by omega⟩).a l (by omega) es Ys +
      if h = 0 then 0 else Fd.ainf h * coverForm (Fd.Winf ⟨0, by omega⟩).a l (by omega) es Ys := by
    rw [hPeq _ (by omega) l es Ys, YMFlow.Lib.Taylor.partCoeff, jetComb_eval hq _ _ h hl]
  rw [← hval]
  have hLs' : Tendsto Ls atTop atTop :=
    tendsto_atTop.2 fun b => (tendsto_atTop.1 hLs (b : ℕ)).mono fun m hm => PNat.coe_le_coe _ _ |>.1 hm
  refine ((hlim _ l es Ys).comp hLs').congr' (Eventually.of_forall fun m => ?_)
  obtain ⟨γ, hγ⟩ := hex (Ls m)
  obtain ⟨r, hr, hc⟩ := F_sub_const K hLR hq Fd.Winf (Ls m) (hF m) hγ
  have e1 : Ptor (Ls m) (l - 2 + 2 * (h : ℕ)) = fun B => ∑ h' : Fin 4,
      if 2 * (h' : ℕ) + 1 ≤ l - 2 + 2 * (h : ℕ) + 2 then
        taylorCoeff (l - 2 + 2 * (h : ℕ) + 2 - 2 * h') (fun s : ℝ => γ h' (s • B)) else 0 :=
    funext fun B => ptor_eq K Fd.Winf (Ls m) hγ (hPtor (Ls m)) (by omega) B
  have hh := Fin.val_castLE (show 3 ≤ 4 by omega) h
  rw [Function.comp_apply, e1, dirDeriv_ptor hγ.1 (Fin.castLE (by omega) h) (by omega) (by omega)]
  symm
  refine YMFlow.Lib.Taylor.dirDeriv_congr_const (k := F m (Fin.castLE (by omega) h) (expField 0) - γ (Fin.castLE (by omega) h) 0)
    (hγ.1 _) hr (fun B hB => ?_) (by omega) _ _
  have := hc (Fin.castLE (by omega) h) (by omega) B hB
  linarith

end YMFlow.M3.Proofs.Reproduction
