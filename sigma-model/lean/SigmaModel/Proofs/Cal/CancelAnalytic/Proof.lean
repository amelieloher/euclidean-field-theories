module

public import SigmaModel.Statements.Cal.Smoothing
import SigmaModel.Statements.Cal.Assembly
import SigmaModel.Proofs.Cal.CancelAnalytic.Sequences
import SigmaModel.Proofs.Cal.CancelAnalytic.Scales
import SigmaModel.Proofs.Cal.CancelAnalytic.Patch

/-!
# CalCancelAnalytic, P2:L4889–4961

The derivative and coefficient sequences of the smoothed tests, from the three statements on
the smoothing (`CalCancelSmoothing`), the contraction of one step (`CalCancelContraction`) and
the remainder (`CalCancelRemainder`). Index `j` of the sequences is the level `i₁ - j`.
The patch multiplier of the statement is the larger of the patch multiplier of the smoothing and
the power of the contraction error.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

/-- The error of the contraction as a power of the logarithm. -/
private theorem contraction_error (Cc Dp Pc C₁ lb b : ℝ) (hCc : 0 < Cc) (hDp : 0 < Dp)
    (hPc : 0 < Pc) (hl0 : 0 ≤ lb) (hb0 : 0 < b) (hC : Cc*(Dp+2)^Pc ≤ C₁) :
    Cc*(1+(⌈Dp*lb⌉₊ : ℝ))^Pc*b^(-(1/2 : ℝ)) ≤ C₁*(1+lb)^(max Dp Pc)*b^(-(1/2 : ℝ)) := by
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hb0.le _)
  have h1l : 1 ≤ 1+lb := by linarith
  have h1 : 1+(⌈Dp*lb⌉₊ : ℝ) ≤ (Dp+2)*(1+lb) := by
    have := (Nat.ceil_lt_add_one (mul_nonneg hDp.le hl0)).le
    have e : (Dp+2)*(1+lb) = 1+(Dp*lb+1)+(Dp+2*lb) := by ring
    linarith
  have h2 : (1+(⌈Dp*lb⌉₊ : ℝ))^Pc ≤ (Dp+2)^Pc*(1+lb)^(max Dp Pc) := by
    refine (Real.rpow_le_rpow (by positivity) h1 hPc.le).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1l (le_max_right _ _)) (by positivity)
  calc Cc*(1+(⌈Dp*lb⌉₊ : ℝ))^Pc ≤ Cc*((Dp+2)^Pc*(1+lb)^(max Dp Pc)) :=
        mul_le_mul_of_nonneg_left h2 hCc.le
    _ = (Cc*(Dp+2)^Pc)*(1+lb)^(max Dp Pc) := by ring
    _ ≤ C₁*(1+lb)^(max Dp Pc) := mul_le_mul_of_nonneg_right hC (by positivity)

/-- The bound on a good patch from the coefficient, the remainder and the localisation. -/
private theorem patch_bound {E : Type*} [NormedAddCommGroup E] (F G : E)
    (c₀ a₀ m ε C₁ Dp lb e : ℝ) (hDp : 0 < Dp) (hl0 : 0 ≤ lb) (hm : m ≤ Dp*lb+1)
    (hε : 0 ≤ ε) (ha : 0 ≤ a₀) (hC : 12*(Dp+1) ≤ C₁) (hG : ‖G‖ ≤ c₀ + 12*m*ε*a₀)
    (hFG : ‖G-F‖ ≤ e) : ‖F‖ ≤ c₀ + C₁*(1+lb)*ε*a₀ + e := by
  have hmid : 12*m*ε*a₀ ≤ C₁*(1+lb)*ε*a₀ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hε) ha
    have h1 : m ≤ (Dp+1)*(1+lb) := by
      have e : (Dp+1)*(1+lb) = Dp*lb+1+(Dp+lb) := by ring
      linarith
    calc 12*m ≤ 12*((Dp+1)*(1+lb)) := by linarith
      _ = (12*(Dp+1))*(1+lb) := by ring
      _ ≤ C₁*(1+lb) := mul_le_mul_of_nonneg_right hC (by linarith)
  have htri := norm_sub_norm_le F G
  rw [norm_sub_rev] at htri
  linarith

theorem CalCancelAnalytic.proof_of (hsm : CalCancelSmoothing.Stmt)
    (hco : CalCancelContraction.Stmt) (hre : CalCancelRemainder.Stmt) :
    CalCancelAnalytic.Stmt := by
  unfold CalCancelSmoothing.Stmt at hsm
  unfold CalCancelContraction.Stmt at hco
  unfold CalCancelRemainder.Stmt at hre
  unfold CalCancelAnalytic.Stmt
  apply Cal.forLargeRules_mono _ (Cal.forLargeRules_and hsm hco)
  intro r hr ⟨⟨Hs, hHs, hsm⟩, ⟨Hc, _, hco⟩⟩
  have ha : 0 < r.a := hr.2.2.2.2.2.2.2.2.2.2.1
  have hCL : 0 < r.CL := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨max Hs Hc, hHs.trans (le_max_left _ _), ?_⟩
  intro l B C c P hB hC hc
  obtain ⟨a₀, ha₀, hsm⟩ := hsm l B C c P hB hC hc r.cut
  obtain ⟨K, hK, hco⟩ := hco l B hB r.cut
  refine ⟨a₀, K, ha₀, hK, fun M D₁ hM hD₁ => ?_⟩
  obtain ⟨Dp, Cs, bs, hDp, hCs, -, hsm⟩ := hsm M D₁ hM hD₁
  obtain ⟨Cc, Pc, bc, hCc, hPc, -, hco⟩ := hco Dp D₁ hDp hD₁
  -- the smallness which the strength must give
  set κ : ℝ := r.a*Real.exp (-r.C₁)/(2*r.CL^2*((r.n : ℝ)-2)) with hκ
  have hn2 : (0 : ℝ) < (r.n : ℝ)-2 := by
    have : (3 : ℝ) ≤ r.n := by exact_mod_cast hr.1
    linarith
  have hκ0 : 0 < κ := by positivity
  obtain ⟨b₁, hb₁, hsmall⟩ := CalCancelAnalytic.numbers Dp D₁ r.CL κ hDp hD₁ hCL hκ0
  set C₁ : ℝ := Cs + Cc*(Dp+2)^Pc + 12*(Dp+1) with hC₁
  have hCc0 : 0 ≤ Cc*(Dp+2)^Pc := by positivity
  have hC₁0 : 0 < C₁ := by positivity
  have hCsC : Cs ≤ C₁ := by linarith
  have hCcC : Cc*(Dp+2)^Pc ≤ C₁ := by linarith
  have h12C : 12*(Dp+1) ≤ C₁ := by linarith
  refine ⟨max Dp Pc, max b₁ (max bs bc), C₁, lt_max_of_lt_left hDp,
    hb₁.trans (le_max_left _ _), hC₁0, ?_⟩
  intro s hs D hH E hE i₀ i₁ hi b h hb hlag mode child F hF hT hvan y
  have hbb1 : b₁ ≤ b := (le_max_left _ _).trans hb
  have hbbs : bs ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbbc : bc ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hb0 : 0 < b := lt_of_lt_of_le one_pos (hb₁.trans hbb1)
  obtain ⟨hl0, hmε, hmκ, hlagb⟩ := hsmall b hbb1
  set lb : ℝ := logScale b with hlb
  set m : ℕ := ⌈Dp*lb⌉₊ with hm
  set ε : ℝ := b^(-(1/4 : ℝ)) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hb0 _
  -- the sides of the levels of the lag contain the patch
  have hchain : r.ChainInput D := hE.1
  have hside : 4*m < s.sideAt true i₁ := by
    refine CalCancelAnalytic.patch_lt_side r D ha hCL hchain i₀ i₁ m (hlagb h hlag) ?_
    rw [show s.n = r.n from hchain.1]
    exact hmκ
  -- the smoothed tests
  obtain ⟨S, hgeo, hrec, hreg, hfirst, hclose⟩ :=
    hsm s hs D ((le_max_left _ _).trans hH) E hE i₀ i₁ hi hbbs hlag mode child F hF hT
  have hstep := hco s hs D ((le_max_right _ _).trans hH) E hE i₀ i₁ hi hbbc hlag mode child F hF
    S hgeo hrec hreg
  -- the coefficients at the top level
  have hn3 : 3 ≤ s.n := hs.1
  have e₀ : Sph s.n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have htop : ∀ x : s.LevelSite true i₁, |S.coeff i₁ x| ≤ Cs*h*b^(-M) := by
    intro x
    have h1 := hclose i₁ hi le_rfl x _
      (CalCancelAnalytic.const_mem_support D r hr hchain i₁ e₀)
      (CalCancelAnalytic.cancelGood_const i₁ x m hε0.le e₀)
    have h2 := (hreg i₁ hi le_rfl x).2.2.2.1 e₀
    rw [h2, hvan x e₀, sub_zero, norm_smul,
      CalCancelAnalytic.norm_harmonic_unit (by omega) l e₀, mul_one, Real.norm_eq_abs] at h1
    exact h1
  -- the two sequences
  let : ∀ i : Fin (s.J+1), Fintype (s.LevelSite true i) := fun i =>
    let := s.levelNeZero hs true i
    inferInstance
  classical
  obtain ⟨a, c', hnon, hc0, hlast, hra, hrc, hcy, hder⟩ :=
    CalCancelAnalytic.sequences
      (X := fun i : Fin (s.J+1) => s.LevelSite true i)
      (fun (i : Fin s.J) (z : s.LevelSite true i.succ) =>
        (if mode = none then {child i z} else (s.grid hs true i).block z :
          Finset (s.LevelSite true i.castSucc)))
      S.coeff (fun i x a => S.derivativeLe hs i x m ε a) i₀ i₁ hi y K
      (Cc*(1+m)^Pc*b^(-(1/2 : ℝ))) (Cs*b^a₀) (Cs*h*b^(-M))
      hK.le (by positivity) (by positivity) (by positivity) hfirst
      (fun i h0 h1 z a c₀ ha0 hc0 hkids => by
        refine hstep i h0 h1 z a c₀ ha0 hc0 fun x hx => hkids x ?_
        by_cases hn : mode = none
        · simp only [hn, ite_true] at hx ⊢
          exact hx
        · simp only [hn, ite_false] at hx ⊢
          exact hx)
      htop
  have hh0 : 0 < h := Nat.sub_pos_of_lt (Fin.lt_def.mp hi)
  have htopC : Cs*h*b^(-M) ≤ C₁*h*b^(-M) := by gcongr
  refine ⟨a, c', hnon, hc0.trans htopC, ?_, hra, fun j hj => ?_, fun V hV hgood => ?_⟩
  · exact hlast.le.trans (mul_le_mul_of_nonneg_right hCsC (by positivity))
  · exact (hrc j hj).trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (contraction_error Cc Dp Pc C₁ lb b hCc hDp hPc hl0 hb0 hCcC)
      (add_nonneg (hnon _ hj).1 (hnon _ hj).2)) _)
  have hgm : cancelGood i₁ y m ε V :=
    CalCancelAnalytic.cancelGood_mono
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hl0)) hgood
  obtain ⟨hvanr, hlocr, hsmr⟩ :=
    CalCancelAnalytic.remainder_regular S hreg i₁ hi le_rfl y
  have ha0 : 0 ≤ a 0 := (hnon 0 hh0).1
  have hrem := hre s hs l S i₁ y m ε (a 0) hε0 ha0 hmε hside hvanr hlocr hsmr hder V hgm
  have hS : ‖S.f i₁ y V‖ ≤ c' 0 + 12*m*ε*a 0 := by
    have e : S.f i₁ y V =
        S.coeff i₁ y • harmonic l (V y : Amb s.n) + S.remainder i₁ y V := by
      simp [Cal.SmoothTests.remainder]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ hrem)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_harmonic_le _ _)).trans hcy
  exact patch_bound (F i₁ y V) (S.f i₁ y V) (c' 0) (a 0) m ε C₁ Dp lb (C₁*h*b^(-M)) hDp hl0
    (Nat.ceil_lt_add_one (mul_nonneg hDp.le hl0)).le hε0.le ha0 h12C hS
    ((hclose i₁ hi le_rfl y V hV hgm).trans htopC)

end SigmaModel
