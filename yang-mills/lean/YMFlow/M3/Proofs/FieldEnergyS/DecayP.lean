module

public import YMFlow.M3.Proofs.FieldEnergyS.DecayN
public import YMFlow.Lib.Critical.Critical01

/-!
# l.fieldenergy, stage A3: decay of the derivatives of `Π_𝔨` at the flat field in the labels

`𝒟_{exp B}(0)(i,φ)` is a smooth function of `B_e` alone (`e` the link of `i`), so its derivatives along a list are
at most `M Π_l [x at e]|Y|`; with the bounds of `𝒩` (`DecayN.nz_dD`) and the Leibniz bound, the derivatives of
`Π_𝔨(i,j) = δ_{ij} - Σ_{φ at the ends of e} 𝒟(0)(i,φ)𝒩(φ,j)` along a list of length `n` are at most
`K e^{-a|i - j|/2} Π_l e^{-a|i - x|}|Y|` (`a = c/(n+1)²`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

/-- `a ↦ ⟨u_α, Ad(exp a)u_β⟩`. -/
def hab (α β : LieIdx N) (a : Lie N) : ℝ := inner ℝ (lieBasis N α) (adSU (expSU a) (lieBasis N β))

/-- The constant of the derivatives of `𝒟(0)` of order `n`. -/
def md (N n : ℕ) : ℝ := 2 + ∑ α : LieIdx N, ∑ β : LieIdx N, ‖iteratedFDeriv ℝ n (hab α β) 0‖

/-- The constant of the derivatives of `𝒟(0)` up to the order `n`. -/
def mds (N n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), md N m

theorem md_nonneg (N n : ℕ) : 0 ≤ md N n := by unfold md; positivity

theorem md_le_mds (N : ℕ) {m n : ℕ} (h : m ≤ n) : md N m ≤ mds N n :=
  Finset.single_le_sum (f := md N) (fun _ _ => md_nonneg N _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- Both ends of a link are at distance at most one from its source. -/
theorem pdist_end_le (e : Link ℤ) {x : Pt ℤ} (h : x = e.1 ∨ x = e.tgt) : pdist x e.1 ≤ 1 := by
  rcases h with rfl | rfl
  · rw [YMFlow.Lib.LatticeSym.pdist_self']; exact Nat.zero_le _
  · have h := YMFlow.Lib.LatticeSym.pdist_tgt ((0, e.2) : Link ℤ)
    rw [YMFlow.Lib.Critical.pdist_sub_zero]
    simpa [Link.tgt, YMFlow.Lib.LatticeSym.pdist_self'] using h

/-- The kernel of `𝒟_{exp B}(0)` as a function of `B_e`. -/
theorem dker_link (i : FLab N) (φ : GLab N) : ∃ F : Lie N → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
    (∀ B : Field ℤ (Lie N), gaugeDKer (expField B) 0 i φ = F (B i.1)) ∧ ∀ n, ‖iteratedFDeriv ℝ n F 0‖ ≤ md N n := by
  obtain ⟨ψ, hψ, hψv⟩ : ∃ ψ : Pt ℤ → Lie N, (∀ U : Field ℤ (SU N),
      gaugeDKer U 0 i φ = inner ℝ (lieBasis N i.2) (gaugeDerivD U 0 ψ i.1)) ∧
      ∀ x, ψ x = 0 ∨ ψ x = lieBasis N φ.2 := by
    refine ⟨_, fun _ => rfl, fun x => ?_⟩
    unfold Pi.single Function.update
    split_ifs with h
    · right; subst h; rfl
    · left; rfl
  set c0 := -inner ℝ (lieBasis N i.2) (ψ i.1.1) with hc0
  set h : Lie N → ℝ := fun a => inner ℝ (lieBasis N i.2) (adSU (expSU a) (ψ i.1.tgt)) with hh
  have hhc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := contDiff_inner_adSU (ContinuousLinearMap.id ℝ (Lie N)) _ _
  refine ⟨fun a => c0 + h a, contDiff_const.add hhc, fun B => ?_, fun n => ?_⟩
  · rw [hψ, YMFlow.Lib.SUChart.gaugeDerivD_zero, inner_add_right, inner_neg_right, expField]
  have hn1 : ∀ x : Lie N, x = 0 ∨ x = lieBasis N φ.2 → ‖x‖ ≤ 1 := fun x hx => by
    rcases hx with rfl | rfl
    · simp
    · rw [(lieBasis N).norm_eq_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h1 : |c0| ≤ 1 := by
      rw [hc0, abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [(lieBasis N).norm_eq_one, one_mul]; exact hn1 _ (hψv _))
    have h2 : |h 0| ≤ 1 := by
      simp only [hh]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(lieBasis N).norm_eq_one, one_mul, YMFlow.Lib.SUChart.expSU_zero', YMFlow.Lib.SUChart.adSU_one]
      exact hn1 _ (hψv _)
    have := (abs_add_le c0 (h 0)).trans (add_le_add h1 h2)
    have h3 : 0 ≤ ∑ α : LieIdx N, ∑ β : LieIdx N, ‖iteratedFDeriv ℝ 0 (hab α β) 0‖ := by positivity
    unfold md; linarith
  · have e1 : iteratedFDeriv ℝ n (fun a => c0 + h a) 0 = iteratedFDeriv ℝ n h 0 := by
      have := iteratedFDeriv_add_apply (f := fun _ : Lie N => c0) (g := h) (x := (0 : Lie N)) (i := n)
        contDiffAt_const (hhc.contDiffAt.of_le (by exact_mod_cast le_top))
      rw [show (fun a => c0 + h a) = (fun _ : Lie N => c0) + h from rfl, this, iteratedFDeriv_const_of_ne hn.ne']
      simp
    rw [e1]
    have h0 : 0 ≤ ∑ α : LieIdx N, ∑ β : LieIdx N, ‖iteratedFDeriv ℝ n (hab α β) 0‖ := by positivity
    rcases hψv i.1.tgt with hz | hz
    · have : h = fun _ => 0 := by funext a; simp only [hh, hz, YMFlow.Lib.SUChart.adSU_zero, inner_zero_right]
      rw [this]
      have e2 : iteratedFDeriv ℝ n (fun _ : Lie N => (0 : ℝ)) 0 = 0 := by
        rw [iteratedFDeriv_const_of_ne hn.ne']; rfl
      rw [e2, norm_zero]; unfold md; linarith
    · have : h = hab i.2 φ.2 := by funext a; simp only [hh, hz, hab]
      rw [this]
      have h4 : ‖iteratedFDeriv ℝ n (hab i.2 φ.2) 0‖ ≤
          ∑ α : LieIdx N, ∑ β : LieIdx N, ‖iteratedFDeriv ℝ n (hab α β) 0‖ :=
        (Finset.single_le_sum (f := fun β => ‖iteratedFDeriv ℝ n (hab i.2 β) 0‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ φ.2)).trans (Finset.single_le_sum
            (f := fun α => ∑ β : LieIdx N, ‖iteratedFDeriv ℝ n (hab α β) 0‖) (fun _ _ => by positivity)
            (Finset.mem_univ i.2))
      unfold md; linarith

/-- **The derivatives of `𝒟(0)(i,φ)` at the flat field along a list.** -/
theorem dker_dD (n : ℕ) (i : FLab N) (φ : GLab N) (l : YMFlow.Lib.Critical.DL N) (hl : l.length ≤ n) :
    |YMFlow.Lib.Taylor.dD (fun B => gaugeDKer (expField B) 0 i φ) 0 l| ≤ mds N n * (l.map (YMFlow.Lib.Critical.wlink i.1)).prod := by
  obtain ⟨F, hF, hFe, hFb⟩ := dker_link i φ
  have e : (fun B => gaugeDKer (expField B) 0 i φ) = fun B => F (B i.1) := funext hFe
  rw [YMFlow.Lib.Critical.dD_eq_dirDeriv, e]
  refine (YMFlow.Lib.Critical.abs_dirDeriv_link_le (hF.contDiffAt.of_le (by exact_mod_cast le_top)) i.1 _ _).trans ?_
  have hP : (l.map (YMFlow.Lib.Critical.wlink i.1)).prod = ∏ r : Fin l.length, (if l[r.1].1 = i.1 then ‖l[r.1].2‖ else 0) := by
    rw [← Fin.prod_univ_fun_getElem l (YMFlow.Lib.Critical.wlink i.1)]; rfl
  rw [hP]
  exact mul_le_mul_of_nonneg_right ((hFb _).trans (md_le_mds N hl))
    (Finset.prod_nonneg fun r _ => by split_ifs <;> simp)

theorem smooth_dker (n : ℕ) (i : FLab N) (φ : GLab N) :
    SmoothSlicesAt n (fun B => gaugeDKer (expField B) 0 i φ) 0 := fun _ es Ys =>
  ((contDiff_dker es Ys i φ).of_le (by exact_mod_cast le_top)).contDiffAt

end YMFlow.M3.Proofs.FieldEnergyS
