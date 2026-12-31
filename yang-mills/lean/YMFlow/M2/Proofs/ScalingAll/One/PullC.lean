module

public import YMFlow.M2.Proofs.ScalingAll.One.PiSum
public import YMFlow.Lib.Resolvent.Resolvent02

/-!
# Part (i) of l.scaling: `J^*F` through `𝓕`

`J^*F(f_1,…,f_n) = Σ_{p_1,…,p_n} (∏_s curl(J1_{f_s})(p_s)) 𝓕(p_1,…,p_n)` when the double series over
`(e_s)`, `(p_s)` converges absolutely.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

attribute [local instance] Lib.Resolvent.normSMulCML

/-- `C_J(p, f) = curl(J1_f)(p)`. -/
@[expose] def Cj (J : Kern) (p : Plaq ℤ) (f : Link ℤ) : ℝ := curl (col J f) p

theorem hasSum_single_mul (l : Link ℤ) (A : Field ℤ ℝ) :
    HasSum (fun e => unitField e l * A e) (A l) := by
  convert hasSum_ite_eq l (A l) using 1
  funext e
  by_cases h : e = l
  · subst h; simp [unitField]
  · simp [unitField, Ne.symm h, h]

theorem hasSum_cc (p : Plaq ℤ) (A : Field ℤ ℝ) : HasSum (fun e => cc p e * A e) (curl A p) := by
  have h := (((hasSum_single_mul (p.1, p.2.1.1) A).add (hasSum_single_mul (p.1 + unit p.2.1.1, p.2.1.2) A)).sub
    (hasSum_single_mul (p.1 + unit p.2.1.2, p.2.1.1) A)).sub (hasSum_single_mul (p.1, p.2.1.2) A)
  have e : (fun e => cc p e * A e) = fun b =>
      unitField b (p.1, p.2.1.1) * A b + unitField b (p.1 + unit p.2.1.1, p.2.1.2) * A b -
        unitField b (p.1 + unit p.2.1.2, p.2.1.1) * A b - unitField b (p.1, p.2.1.2) * A b := by
    funext e
    simp only [cc, curl]
    ring
  rw [e]
  exact h

theorem cc_support (p : Plaq ℤ) : (Function.support (cc p)).Finite := by
  refine (Set.finite_range p.links).subset fun e he => ?_
  obtain ⟨k, hk⟩ := exists_link_of_cc he
  exact ⟨k, hk⟩

/-- `F(es) = Σ_ps (∏ cc) 𝓕(ps)` as a `tsum`. -/
theorem coef_curl_tsum {l : ℕ} {F : Form N l} {𝓕 : PForm N l} (hF : PForm.Factorises F 𝓕)
    (es : Fin l → Link ℤ) : F es = ∑' ps, (∏ s, cc (ps s) (es s)) • 𝓕 ps := by
  rw [coef_curl hF es, tsum_eq_sum]
  intro ps hps
  simp only [Fintype.mem_piFinset, not_forall] at hps
  obtain ⟨s, hs⟩ := hps
  rw [Finset.prod_eq_zero (Finset.mem_univ s) (cc_eq_zero hs), zero_smul]

theorem summable_coef_curl {l : ℕ} (𝓕 : PForm N l) (es : Fin l → Link ℤ) :
    Summable fun ps => (∏ s, cc (ps s) (es s)) • 𝓕 ps := by
  refine summable_of_ne_finset_zero (s := Fintype.piFinset (fun s => plaqAround {es s})) fun ps hps => ?_
  simp only [Fintype.mem_piFinset, not_forall] at hps
  obtain ⟨s, hs⟩ := hps
  rw [Finset.prod_eq_zero (Finset.mem_univ s) (cc_eq_zero hs), zero_smul]

/-- **`J^*F` through `𝓕`**, given the absolute convergence of the double series. -/
theorem pull_curl {l : ℕ} {J : Kern} {F : Form N l} {𝓕 : PForm N l} (hF : PForm.Factorises F 𝓕)
    (fs : Fin l → Link ℤ)
    (hsum : Summable fun x : (Fin l → Link ℤ) × (Fin l → Plaq ℤ) =>
      ‖(∏ s, J (x.1 s) (fs s) * cc (x.2 s) (x.1 s)) • 𝓕 x.2‖) :
    formPullK J F fs = ∑' ps, (∏ s, Cj J (ps s) (fs s)) • 𝓕 ps := by
  let E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ
  let T : (Fin l → Link ℤ) → (Fin l → Plaq ℤ) → E :=
    fun es ps => (∏ s, J (es s) (fs s) * cc (ps s) (es s)) • 𝓕 ps
  have e1 : ∀ es, (∏ s, J (es s) (fs s)) • F es = ∑' ps, T es ps := by
    intro es
    rw [coef_curl_tsum hF es, ← (summable_coef_curl 𝓕 es).tsum_const_smul]
    refine tsum_congr fun ps => ?_
    simp only [T, smul_smul, Finset.prod_mul_distrib]
  have hU : Summable (Function.uncurry T) := Summable.of_norm (E := E) hsum
  have h1 : ∀ es, Summable (T es) := fun es =>
    Summable.of_norm (E := E) (hsum.comp_injective (i := fun ps => (es, ps)) fun _ _ h => (Prod.mk.inj h).2)
  have h2 : ∀ ps, Summable fun es => T es ps := fun ps =>
    Summable.of_norm (E := E) (hsum.comp_injective (i := fun es => (es, ps)) fun _ _ h => (Prod.mk.inj h).1)
  unfold formPullK
  simp_rw [e1]
  rw [← hU.tsum_comm' h1 h2]
  refine tsum_congr fun ps => ?_
  have hfin : ∀ s : Fin l, Summable fun e => ‖J e (fs s) * cc (ps s) e‖ := fun s =>
    summable_of_hasFiniteSupport ((cc_support (ps s)).subset fun e he => by
      intro h0; apply he; simp [h0])
  obtain ⟨hS, hprod⟩ := pi_prod_tsum l (fun s e => J e (fs s) * cc (ps s) e) hfin
  have hS' : Summable fun es : Fin l → Link ℤ => ∏ s, J (es s) (fs s) * cc (ps s) (es s) := hS.of_norm
  simp only [T]
  rw [hS'.tsum_smul_const (𝓕 ps), hprod]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Cj, ← (hasSum_cc (ps s) (col J (fs s))).tsum_eq]
  exact tsum_congr fun e => by rw [col, mul_comm]

end YMFlow.M2.Proofs.ScalingAll
