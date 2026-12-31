module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.KmAll.Lim2

/-!
# Lemma l.km (Lemma 6.4): the forms `K_m`, their limit, and the rates

The clauses of Statements 4.10 (`Km`) and 4.12 (`KmStrip`), the bound of (e.conj) (`Symbols`), the
integrability of `Ĝ_m` (`Analytic`, part (o)) and the Lipschitz bound of 4.9(v) (`Fluctuation`) are
collected in `Hyp` (`KmAll/Setup`). The constants are `c = min c_Km c_strip`, `ν = ν_strip/8` and a
sum `C` of the constants of the clauses. Helpers, in the order of the proof:
* `GRate`: `𝒟_m` contains every real `k` with `|h(k)|² ≠ 0`; `Ĝ_{m+n} - Ĝ_m = S_m(Ĝ_n - |h|⁻²)`
  and the rate `C b^{-2m}`;
* `Pre`, `Kern`, `Holo`, `Setup`: the transverse inverse from the Loewner bounds (the domain
  clauses), the analytic extension of a symbol from the decay of the kernel, `Body` for `K_m`;
* `Inv`, `Rate`: Fourier inversion and the rate (iii);
* `Lim1`, `Lim2`: existence of the limits, `Body` for every pair of limits, `(K_∞)' = K_∞`, the rates
  of the limits.
The files `Alias`, `Dir`, `Mat`, `Tjz`, `Ghat`, `MNorm`, `Symb`, `Sum` are copies of M1 proof files
(`Proofs/Km/*`, `Proofs/KmStrip/Sum.lean`) with the namespace changed.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.KmAll

open YMFlow

/-- **Lemma l.km** (06:208-220). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.Symbols.Stmt N ε K) →
    (_root_.YMFlow.Km.Stmt N ε K) → (_root_.YMFlow.KmStrip.Stmt N ε K) →
    (_root_.YMFlow.Analytic.Stmt N ε K) → _root_.YMFlow.M2.KmAll.Stmt N ε K := by
  intro N ε K hF hS hKm hKS hA
  obtain ⟨_, CS, _, hCS, hj⟩ := hS
  obtain ⟨-, cK, CK, hcK, hCK, hm⟩ := hKm
  obtain ⟨cs, νs, Cs, hcs, hcs1, hνs, hstrip⟩ := hKS
  obtain ⟨-, hPO, -⟩ := hA
  let H : Hyp K :=
    { cK := cK, CK := CK, cs := cs, νs := νs, Cs := Cs, CS := CS, hcK := hcK, hCK := hCK,
      hcs := hcs, hcs1 := hcs1, hνs := hνs, hCS := hCS, km := fun m => hm m,
      strip := fun m => ⟨(hstrip m).1, (hstrip m).2⟩, conj := fun j => (hj j).2.2.1,
      po := fun m => (hPO m).2.1 }
  exact ⟨H.kmDomain, fun m k hk => indm_of_hsq Hyp.hb0' m hk, H.c, H.ν, H.C, H.hc, H.hc1, H.hν,
    H.hC, fun m n => ⟨H.body m, fun k hk => H.ghat_rate' m n hk, H.kseq_rate m n⟩, H.exists_kinf,
    H.exists_ghat, fun Kinf G hK hG => ⟨H.body_inf hK hG, H.kinf_prime hF hK,
      fun m => ⟨H.kinf_rate hK m, fun k hk => H.g_rate hG m hk⟩⟩⟩

end YMFlow.M2.Proofs.KmAll
