module

public import YMFlow.M3.Proofs.FieldEnergyS.PiT

/-!
# l.fieldenergy, Part B: the lines `Π_𝔨𝒢^𝒯Π_𝔨*` along coarse lines (B:69)

The coefficients of the lines at `U_*(exp(sA_m))` on the tori are decaying kernels and converge to the product of the limits of the
coefficients of `Π_𝔨`, `𝒢^𝒯` and `Π_𝔨*` (`LJ_both`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type}

/-- The lines at `U_*(exp(B))` on the tori. -/
def lF (K : Construction N ε) (W0 : LocalAction N c₀ Cj) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)) (G : GaugeCond N T TT) (m : ℕ)
    (i j : FLabT (YMFlow.Lib.Critical.fS K Lc m) N) : Field (Torus (Lc m)) (Lie N) → ℝ :=
  fun B => lineT K W0 (expField B) (UT m (expField B)) (G.tgT (YMFlow.Lib.Critical.fS K Lc m)) (G.onT (YMFlow.Lib.Critical.fS K Lc m)) i j

/-- The limit of the coefficients of the lines. -/
def lZJ (K : Construction N ε) (G : GaugeCond N T TT) (UZ : Field ℤ (SU N) → Field ℤ (SU N))
    (CZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (u : FLab N → ℝ) : ℕ → FLab N → FLab N → ℝ :=
  YMFlow.Lib.Critical.cv (PZJ K.b G (YMFlow.Lib.Critical.ulim UZ u)) (YMFlow.Lib.Critical.cv (YMFlow.Lib.Critical.tZJ K CZ u) fun n l j => PZJ K.b G (YMFlow.Lib.Critical.ulim UZ u) n j l)

variable {K : Construction N ε} {W0 : LocalAction N c₀ Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

variable (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C)
  {θ a : ℝ} {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ}

include h g

omit g in
theorem CSeq.lF_eq (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m : ℕ) (i j : FLabT (YMFlow.Lib.Critical.fS K Lc m) N) :
    (fun s : ℝ => lF K W0 UT G m i j (s • A m)) =ᶠ[𝓝 0] fun s => ∑' k, PF K.b G (YMFlow.Lib.Critical.fS K Lc) m i k (YMFlow.Lib.Critical.gam K UT A m s) *
      ∑' l, YMFlow.Lib.Critical.tF K W0 UT m k l (s • A m) * PF K.b G (YMFlow.Lib.Critical.fS K Lc) m j l (YMFlow.Lib.Critical.gam K UT A m s) := by
  filter_upwards [h.gam_exp A m] with s hs
  unfold lF lineT PF YMFlow.Lib.Critical.tF
  rw [hs, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem CSeq.LJ_eq (H : HaarChart N) (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m : ℕ) {n : ℕ} (hn : n ≤ 2)
    (i j : FLabT (YMFlow.Lib.Critical.fS K Lc m) N) :
    YMFlow.Lib.Critical.CJ (lF K W0 UT G) A m n i j = YMFlow.Lib.Critical.cv (TJ (PF K.b G (YMFlow.Lib.Critical.fS K Lc)) (YMFlow.Lib.Critical.gam K UT A) m)
      (YMFlow.Lib.Critical.cv (YMFlow.Lib.Critical.CJ (YMFlow.Lib.Critical.tF K W0 UT) A m) fun n l j => TJ (PF K.b G (YMFlow.Lib.Critical.fS K Lc)) (YMFlow.Lib.Critical.gam K UT A) m n j l) n i j := by
  have hP : ∀ i j, ContDiffAt ℝ 2 (fun s => PF K.b G (YMFlow.Lib.Critical.fS K Lc) m i j (YMFlow.Lib.Critical.gam K UT A m s)) 0 := fun i j =>
    ContDiffAt.comp (g := PF K.b G (YMFlow.Lib.Critical.fS K Lc) m i j) (0 : ℝ)
      (by rw [h.gam_zero H]; exact g.PF_smooth m i j) (h.gam_smooth A m)
  have hC : ∀ i j, ContDiffAt ℝ 2 (fun s : ℝ => YMFlow.Lib.Critical.tF K W0 UT m i j (s • A m)) 0 := fun i j =>
    ContDiffAt.comp (g := YMFlow.Lib.Critical.tF K W0 UT m i j) (0 : ℝ) (by simpa using h.tF_smooth m i j) (YMFlow.Lib.Critical.line_smooth _)
  have e : YMFlow.Lib.Critical.CJ (lF K W0 UT G) A m n i j = taylorCoeff n fun s => ∑' k, PF K.b G (YMFlow.Lib.Critical.fS K Lc) m i k (YMFlow.Lib.Critical.gam K UT A m s) *
      ∑' l, YMFlow.Lib.Critical.tF K W0 UT m k l (s • A m) * PF K.b G (YMFlow.Lib.Critical.fS K Lc) m j l (YMFlow.Lib.Critical.gam K UT A m s) := by
    unfold YMFlow.Lib.Critical.CJ taylorCoeff
    rw [((CSeq.lF_eq (h := h)) A m i j).iteratedDeriv_eq n]
  rw [e, YMFlow.Lib.Critical.tc_cv (f := fun i k s => PF K.b G (YMFlow.Lib.Critical.fS K Lc) m i k (YMFlow.Lib.Critical.gam K UT A m s))
    (g := fun k j s => ∑' l, YMFlow.Lib.Critical.tF K W0 UT m k l (s • A m) * PF K.b G (YMFlow.Lib.Critical.fS K Lc) m j l (YMFlow.Lib.Critical.gam K UT A m s)) hP
    (fun k j => contDiffAt_tsum_fin fun l => (hC k l).mul (hP j l)) hn]
  unfold YMFlow.Lib.Critical.cv
  refine tsum_congr fun k => Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_antidiagonal.1 hq
  have h2 := YMFlow.Lib.Critical.tc_cv (f := fun k l s => YMFlow.Lib.Critical.tF K W0 UT m k l (s • A m))
    (g := fun l j s => PF K.b G (YMFlow.Lib.Critical.fS K Lc) m j l (YMFlow.Lib.Critical.gam K UT A m s)) hC (fun l j => hP j l) (n := q.2) (by omega) k j
  beta_reduce
  rw [h2]
  rfl

/-- The coefficients of `Π_𝔨` along the critical fields. -/
theorem CSeq.PJ_both (H : HaarChart N) (hA : YMFlow.Lib.Critical.CLine h.hL θ A u) (hr : YMFlow.Lib.Critical.Rates K c c₁ a θ) :
    YMFlow.Lib.Critical.Dec (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) a θ 32 (TJ (PF K.b G (YMFlow.Lib.Critical.fS K Lc)) (YMFlow.Lib.Critical.gam K UT A)) ∧
      YMFlow.Lib.Critical.Cvg (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) (TJ (PF K.b G (YMFlow.Lib.Critical.fS K Lc)) (YMFlow.Lib.Critical.gam K UT A)) (PZJ K.b G (YMFlow.Lib.Critical.ulim UZ u)) := by
  have p := h.fpath H hA hr.θ0 (hr.le (by norm_num)) hr.ac₁'
  have h1 := g.PiJ p hr.θ0 (by norm_num) (hr.le (by norm_num)) hr.ac
  rwa [show (6 : ℝ) * 4 + 8 = 32 by norm_num] at h1

/-- **The coefficients of the lines along coarse lines.** -/
theorem CSeq.LJ_both (H : HaarChart N) (hA : YMFlow.Lib.Critical.CLine h.hL θ A u) (hr : YMFlow.Lib.Critical.Rates K c c₁ a θ) :
    YMFlow.Lib.Critical.Dec (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) a θ 102 (YMFlow.Lib.Critical.CJ (lF K W0 UT G) A) ∧
      YMFlow.Lib.Critical.Cvg (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.CJ (lF K W0 UT G) A) (lZJ K G UZ CZ u) := by
  obtain ⟨dP, cP⟩ := (CSeq.PJ_both (h := h)) g H hA hr
  obtain ⟨dC, cC⟩ := h.CJ_both hA hr.θ0 (hr.le (by norm_num)) hr.ac₁
  have dP' := (Dec.swap (h := dP)) hr.θ0.le (by norm_num)
  have d1 := (Dec.cv (h := dC)) dP' hr.θ0 (by norm_num) (by norm_num) (hr.le (by norm_num))
  have c1 := YMFlow.Lib.Critical.Cvg.cv dC dP' cC (Cvg.swap (c := cP)) hr.θ0 (by norm_num) (by norm_num) (hr.le (by norm_num))
  have d2 := (Dec.cv (h := dP)) d1 hr.θ0 (by norm_num) (by norm_num) (hr.le (by norm_num))
  have c2 := YMFlow.Lib.Critical.Cvg.cv dP d1 cP c1 hr.θ0 (by norm_num) (by norm_num) (hr.le (by norm_num))
  have e : (32 : ℝ) + (4 + 2 * 32 + 1) + 1 = 102 := by norm_num
  rw [e] at d2
  exact ⟨d2.congr (Eventually.of_forall fun m n hn i j => (CSeq.LJ_eq (h := h)) g H A m hn i j),
    c2.congr (Eventually.of_forall fun m n hn i j => (CSeq.LJ_eq (h := h)) g H A m hn i j)⟩

end YMFlow.M3.Proofs.FieldEnergyS
