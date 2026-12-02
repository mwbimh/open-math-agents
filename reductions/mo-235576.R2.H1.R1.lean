import OMAReductions.R_mo_235576_R2

/-!
# Recovering one prime power from the divisor sum of the remaining cofactor

Credit: @mwbimh. For K = 3^(2t+1), write D(m) = K m² − (K−1) σ(m²).
Removing a prime power from a putative solution gives a quotient and a remainder
that determine both the prime and its even power. If the core has two prime
factors, clearing both geometric denominators forces their exponents to be one.
Quadratic reciprocity forces both primes into the class 11 modulo 12.
The first remaining hypothesis is a finite interval test for each t. The second
uses only the smaller cofactor and tests the prime-power status of one integer.
-/

namespace OMA.R_mo_235576_R2_H1_R1
open Finset ArithmeticFunction

theorem geom_correct (p e : ℕ) : (∑ j ∈ range e, (p:ℤ)^j)*((p:ℤ)-1)=(p:ℤ)^e-1 := by
  exact geom_sum_mul _ _

theorem strip (K : ℤ) (m p e : ℕ) (hp : p.Prime) (hmp : m.Coprime p) :
    ((K:ℤ)*((m*p^e):ℕ)^2-((K:ℤ)-1)*(sigma 1 ((m*p^e)^2):ℤ))-((K:ℤ)*(m:ℕ)^2-((K:ℤ)-1)*(sigma 1 (m^2):ℤ)) =
      ((p:ℤ)*((K:ℤ)*(m:ℕ)^2-((K:ℤ)-1)*(sigma 1 (m^2):ℤ))-K*(m:ℤ)^2)*(∑ j ∈ range (e*2), (p:ℤ)^j) := by
  have mulσ : sigma 1 ((m*p^e)^2) =
      sigma 1 (m^2)*(∑ j ∈ range (e*2+1), p^j) := by
    rw [mul_pow,← pow_mul,isMultiplicative_sigma.map_mul_of_coprime
      ((hmp.pow_left 2).pow_right (e*2)),sigma_one_apply_prime_pow hp]
  have castσ : (sigma 1 ((m*p^e)^2):ℤ) =
      (sigma 1 (m^2):ℤ)*((∑ j ∈ range (e*2), (p:ℤ)^j)+(p:ℤ)^(e*2)) := by
    rw [mulσ,sum_range_succ]
    push_cast
    rfl
  rw [castσ]
  push_cast
  rw [mul_pow,← pow_mul]
  have hgeom := geom_correct p (e*2)
  linear_combination -(K*(m:ℤ)^2-(K-1)*(sigma 1 (m^2):ℤ))*hgeom

theorem recover (N D p S : ℤ) (hN : 0  <  N) (hp : 0  <  p) (hS : 0  <  S)
    (notdiv : ¬ p ∣ N) (eqn : D-1=(N-p*D)*S) :
    1  <  D ∧ 0  <  N%D ∧ N/D=p ∧ (N%D)*S=D-1 := by
  have pos : 0  <  D := by
    by_contra! hd
    have hpd := mul_nonpos_of_nonneg_of_nonpos hp.le hd
    have hmul := mul_pos (sub_pos.mpr (lt_of_le_of_lt hpd hN)) hS
    omega
  have nz : N-p*D ≠ 0 := fun e => notdiv ⟨D,sub_eq_zero.mp e⟩
  have rempos : 0  <  N-p*D := by
    by_contra! h
    have hmul := mul_neg_of_neg_of_pos (lt_of_le_of_ne h nz) hS
    omega
  let R := N-p*D
  have hsmall : R  <  D := by
    change N-p*D  <  D
    nlinarith [mul_nonneg rempos.le (show 0≤S-1 by omega)]
  have decomp : N=R+D*p := by dsimp [R]; ring
  have r0 : 0≤R := rempos.le
  have rem : N%D=R := by
    rw [decomp,Int.add_mul_emod_self_left,Int.emod_eq_of_lt r0 hsmall]
  have quot : N/D=p := by
    rw [decomp,mul_comm D p,Int.add_mul_ediv_right _ _ pos.ne',Int.ediv_eq_zero_of_lt r0 hsmall,zero_add]
  exact ⟨by omega,rem ▸ rempos,quot,by rw [rem]; exact eqn.symm⟩

/-- Product form of the two-prime identity after clearing both geometric denominators. -/
theorem pair_equation (K : ℤ) (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (h : ((K:ℤ)*((p^a*q^b):ℕ)^2-((K:ℤ)-1)*(sigma 1 ((p^a*q^b)^2):ℤ))=1) :
    let P : ℤ := p
    let Q : ℤ := q
    let X := P^(a*2)
    let Y := Q^(b*2)
    (K*(K-1)-(P-K)*(Q-K))*X*Y =
      (K-1)*(P*X+Q*Y-1)-(P-1)*(Q-1) := by
  dsimp only
  have cs (t i : ℕ) (ht : t.Prime) :
      (sigma 1 (t^i):ℤ)*((t:ℤ)-1)=(t:ℤ)^(i+1)-1 := by
    rw [sigma_one_apply_prime_pow ht]
    push_cast
    exact geom_sum_mul _ _
  have hprod : sigma 1 ((p^a*q^b)^2) = sigma 1 (p^(a*2))*sigma 1 (q^(b*2)) := by
    rw [mul_pow,← pow_mul,← pow_mul]
    exact isMultiplicative_sigma.map_mul_of_coprime (((hp.coprime_iff_not_dvd.mpr
      (fun d => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))).pow_left _).pow_right _)
  rw [hprod] at h
  push_cast at h
  rw [mul_pow,← pow_mul,← pow_mul] at h
  have hp' := cs p (a*2) hp
  have hq' := cs q (b*2) hq
  rw [pow_succ] at hp' hq'
  linear_combination -((p:ℤ)-1)*((q:ℤ)-1)*h -
    (K-1)*((sigma 1 (q^(b*2)):ℤ)*((q:ℤ)-1))*hp' -
    (K-1)*((p:ℤ)^(a*2)*p-1)*hq'

theorem pair_bounds {K p q X Y : ℤ} (hK : 2 ≤ K) (hp : K < p) (hq : p≤q)
    (hX : p^2≤X) (hY : q^2≤Y)
    (eqn : (K*(K-1)-(p-K)*(q-K))*X*Y =
      (K-1)*(p*X+q*Y-1)-(p-1)*(q-1)) :
    p < 2*K ∧ q < K^2 ∧ X < p^4 := by
  let E := K*(K-1)-(p-K)*(q-K)
  change E*X*Y=_ at eqn
  have px : 0 < X := by nlinarith [sq_nonneg (p-1)]
  have qy : 0 < Y := by nlinarith [sq_nonneg (q-1)]
  have pq : p*q ≤ q*Y := by
    rw [mul_comm p q]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q-1)]) (by omega)
  have Epos : 0 < E := by
    by_contra! he
    have eh := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg he px.le) qy.le
    have sign : 0 ≤ p*X+q*Y-1 := by nlinarith [mul_pos (show 0 < p by omega) px,mul_pos (show 0 < q by omega) qy]
    nlinarith [mul_nonneg (show 0≤K-2 by omega) sign,mul_pos (show 0 < p by omega) px]
  have strict : (p-K)*(q-K) < K*(K-1) := by dsimp [E] at Epos; omega
  have smallP : p < 2*K := by
    by_contra! big
    nlinarith [mul_le_mul (show K≤p-K by omega) (show K≤q-K by omega)
      (show 0≤K by omega) (show 0≤p-K by omega)]
  have smallQ : q < K^2 := by
    nlinarith [mul_nonneg (show 0≤p-K-1 by omega) (show 0≤q-K by omega)]
  refine ⟨smallP,smallQ,?_⟩
  by_contra! bigX
  have b1 : (K-1)*p*p ≤ (p-1)*Y := by
    have hpy : p^2 ≤ Y := le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0≤q+p by omega)]) hY
    nlinarith [mul_nonneg (show 0≤p-1 by omega) (sub_nonneg.mpr hpy),
      mul_nonneg (show 0≤p-K by omega) (sq_nonneg p)]
  have b2 : (K-1)*q*p  <  X := by
    have q2 : q < p^2 := lt_of_lt_of_le smallQ (by nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (show 0≤p+K by omega)])
    calc (K-1)*q*p  <  p*q*p := by gcongr <;> omega
         _ ≤ p*(p^2)*p := by gcongr <;> omega
         _ ≤ X := by nlinarith
  have major : X*Y ≤ E*X*Y := by nlinarith [mul_nonneg (show 0≤E-1 by omega) (mul_nonneg px.le qy.le)]
  have minor : E*X*Y  <  (K-1)*p*X + (K-1)*q*Y := by
    nlinarith [mul_nonneg (show 0≤p-1 by omega) (show 0≤q-1 by omega)]
  have scaled := mul_lt_mul_of_pos_right (lt_of_le_of_lt major minor) (show 0 < p by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr b1) px.le,mul_pos (sub_pos.mpr b2) qy]

theorem data_of_solution (K m p e : ℕ) (hK : 1 < K) (hm : 0 < m) (hkp : K < p)
    (hp : p.Prime) (hmp : m.Coprime p) (he : 0 < e)
    (eqn : ((K:ℤ)*((m*p^e):ℕ)^2-((K:ℤ)-1)*(sigma 1 ((m*p^e)^2):ℤ))=1) :
    let N : ℤ := (K:ℤ)*m^2
    let D := ((K:ℤ)*(m:ℕ)^2-((K:ℤ)-1)*(sigma 1 (m^2):ℤ))
    let R := N%D
    1 < D ∧ 0 < R ∧ N/D=(p:ℤ) ∧ R*(∑ j ∈ range (e*2), (p:ℤ)^j)=D-1 ∧
      R*(p:ℤ)^(e*2)=N-D-p+1 ∧ (p:ℤ)^(e*2) < N := by
  dsimp only
  let N : ℤ := (K:ℤ)*m^2
  let D := ((K:ℤ)*(m:ℕ)^2-((K:ℤ)-1)*(sigma 1 (m^2):ℤ))
  have hn : 0 < N := by dsimp [N]; positivity
  have hp0 : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have Spos : 0 < (∑ j ∈ range (e*2), (p:ℤ)^j) := by
    apply sum_pos' (fun i _ => by positivity)
    exact ⟨0,mem_range.mpr (by omega),by simp⟩
  have notdiv : ¬ (p:ℤ) ∣ N := by
    intro h
    dsimp [N] at h
    have dvdN : p ∣ K*m^2 := by exact_mod_cast h
    rcases hp.dvd_mul.mp dvdN with d|d
    · exact (Nat.not_dvd_of_pos_of_lt (by omega) hkp) d
    · exact (hp.coprime_iff_not_dvd.mp hmp.symm) (hp.dvd_of_dvd_pow d)
  have step := strip K m p e hp hmp
  rw [eqn] at step
  have displayed : D-1=(N-p*D)*(∑ j ∈ range (e*2), (p:ℤ)^j) := by
    dsimp [D,N]
    linear_combination -step
  obtain ⟨dpos,rpos,quot,rep⟩ := recover N D p ((∑ j ∈ range (e*2), (p:ℤ)^j)) hn hp0 Spos notdiv displayed
  have residual : N%D=N-p*D := by
    have hh := Int.emod_add_ediv_mul N D
    rw [quot] at hh
    omega
  have powid : N%D*(p:ℤ)^(e*2)=N-D-p+1 := by
    have geomEq := geom_correct p (e*2)
    linear_combination (p-1:ℤ)*rep - (N%D)*geomEq + residual
  refine ⟨dpos,rpos,quot,rep,powid,?_⟩
  have powpos : 0 < (p:ℤ)^(e*2) := by positivity
  nlinarith [mul_nonneg (show 0≤N%D-1 by omega) powpos.le]

theorem two_primes (K p q a b : ℕ) (hK : 1 < K) (hp : p.Prime) (hq : q.Prime)
    (hkp : K < p) (hpq : p < q) (ha : 0 < a) (hb : 0 < b)
    (eqn : ((K:ℤ)*((p^a*q^b):ℕ)^2-((K:ℤ)-1)*(sigma 1 ((p^a*q^b)^2):ℤ))=1) : p < 2*K ∧ a=1 ∧ b=1 := by
  have heq := pair_equation K p q a b hp hq hpq.ne eqn
  have hp1 : 1≤(p:ℤ) := by exact_mod_cast hp.one_lt.le
  have hq1 : 1≤(q:ℤ) := by exact_mod_cast hq.one_lt.le
  obtain ⟨ple,_,expo⟩ := pair_bounds (K := (K:ℤ)) (p := (p:ℤ)) (q := (q:ℤ))
    (by exact_mod_cast hK) (by exact_mod_cast hkp) (by exact_mod_cast hpq.le)
    (pow_le_pow_right₀ hp1 (show 2≤a*2 by omega))
    (pow_le_pow_right₀ hq1 (show 2≤b*2 by omega)) heq
  have ea : a=1 := by
    by_contra! hn
    exact (not_le_of_gt expo) (pow_le_pow_right₀ hp1 (by omega))
  subst a
  simp only [pow_one] at eqn
  have cop := hp.coprime_iff_not_dvd.mpr
    (fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have dat := data_of_solution K p q b hK hp.pos (hkp.trans hpq) hq cop hb eqn
  refine ⟨by exact_mod_cast ple,rfl,?_⟩
  have bound := dat.2.2.2.2.2
  by_contra! bn
  have lower := pow_le_pow_right₀ hq1 (show 4≤b*2 by omega)
  have h1 : (K:ℤ) < q := by exact_mod_cast hkp.trans hpq
  have h2 : (p:ℤ)≤q := by exact_mod_cast hpq.le
  have h3 : (K:ℤ)*p^2  <  (q:ℤ)^4 := by
    have hqpos : 0 < (q:ℤ) := by omega
    calc (K:ℤ)*p^2 ≤ (K:ℤ)*q^2 := by gcongr
         _  <  (q:ℤ)*q^2 := by gcongr
         _ ≤ (q:ℤ)^4 := by nlinarith [mul_nonneg (show 0≤(q:ℤ)-1 by omega) (show 0≤(q:ℤ)^3 by positivity)]
  linarith

theorem residues_of_sigma_divisor (t n d : ℕ) (odd : Odd d)
    (dvd : d ∣ sigma 1 (n^2)) (eqn : ((3:ℤ)^(t*2+1)*(n:ℕ)^2-((3:ℤ)^(t*2+1)-1)*(sigma 1 (n^2):ℤ))=1) :
    d%12=1 ∨ d%12=11 := by
  obtain ⟨u,hu⟩ := dvd
  let x : ℤ := (3:ℤ)^t*n
  have idn : (3:ℤ)*x^2-1=(d:ℤ)*(((3:ℤ)^(t*2+1)-1)*u) := by
    rw [hu] at eqn
    push_cast at eqn
    dsimp [x]
    simp only [pow_succ (3:ℤ) (t*2),pow_mul] at eqn ⊢
    linear_combination eqn
  have eqmod : (3:ℤ)*x^2 ≡ 1 [ZMOD (d:ℤ)] := by
    apply Int.ModEq.symm
    exact Int.modEq_iff_dvd.mpr ⟨_,idn⟩
  have jac := jacobiSym.mod_left' eqmod
  rw [jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.one_left] at jac
  have j1 : jacobiSym 3 d=1 := by
    rcases jacobiSym.trichotomy x d with h|h|h <;> simpa [h] using jac
  rw [jacobiSym.mod_right 3 odd] at j1
  change jacobiSym 3 (d%12)=1 at j1
  have od : d%2=1 := Nat.odd_iff.mp odd
  have bounds := Nat.mod_lt d (by decide : 0 < 12)
  interval_cases rem : d%12 <;> first | omega | norm_num at j1

theorem prime_residue (t n a : ℕ) (ha : a.Prime) (above : 3  <  a)
    (dv : a^2+a+1 ∣ sigma 1 (n^2)) (eqn : ((3:ℤ)^(t*2+1)*(n:ℕ)^2-((3:ℤ)^(t*2+1)-1)*(sigma 1 (n^2):ℤ))=1) :
    a%12=11 := by
  have ao := ha.odd_of_ne_two (by omega)
  have hodd : Odd (a^2+a+1) := by
    rcases ao with ⟨k,hk⟩
    exact ⟨2*k^2+3*k+1,by rw [hk]; ring⟩
  have h := residues_of_sigma_divisor t n _ hodd dv eqn
  have hm := Nat.mod_modEq a 12
  have red : ((a%12)^2+a%12+1)%12=(a^2+a+1)%12 := ((hm.pow 2).add hm).add_right 1
  rw [←red] at h
  have oddr := Nat.odd_iff.mp ao
  have three : ¬ 3 ∣ a := fun d => (by omega : 3≠a) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp d)
  have bound := Nat.mod_lt a (by decide : 0  <  12)
  interval_cases r : a%12 <;> norm_num at h <;> omega

theorem paired_residues (t p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (above : 3  <  p) (pq : p  <  q) (eqn : ((3:ℤ)^(t*2+1)*((p*q):ℕ)^2-((3:ℤ)^(t*2+1)-1)*(sigma 1 ((p*q)^2):ℤ))=1) :
    p%12=11 ∧ q%12=11 := by
  have primeSum (a : ℕ) (ha : a.Prime) : sigma 1 (a^2)=a^2+a+1 := by
    rw [sigma_one_apply_prime_pow ha]
    norm_num [sum_range_succ]
    ring
  have cp := hp.coprime_iff_not_dvd.mpr
    (fun d => pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
  have prod : sigma 1 ((p*q)^2) = (p^2+p+1)*(q^2+q+1) := by
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((cp.pow_left 2).pow_right 2),
      primeSum p hp,primeSum q hq]
  exact ⟨prime_residue t (p*q) p hp above (prod ▸ dvd_mul_right _ _) eqn,
    prime_residue t (p*q) q hq (above.trans pq) (prod ▸ dvd_mul_left _ _) eqn⟩

/-- Finite two-prime test at each power of three. -/
def H1 : Prop := ∀ t p : ℕ, 0 < t →
  let K : ℕ := 3^(t*2+1)
  K < p → p < 2*K → p.Prime → p%12=11 →
  let N : ℤ := (K:ℤ)*p^2
  let D : ℤ := 1+((p:ℤ)-K)*(p+1)
  let q := (N/D).toNat
  p < q → q.Prime → q%12=11 → (N%D)*((q:ℤ)+1) ≠ D-1

/-- The smallest removed prime and its even power are both computed from the cofactor. -/
def H2 : Prop := ∀ t m : ℕ, 0 < t → 1 < m → Odd m → ¬ IsPrimePow m →
  let K : ℕ := 3^(t*2+1)
  let N : ℤ := (K:ℤ)*m^2
  let D := ((K:ℤ)*(m:ℕ)^2-((K:ℤ)-1)*(sigma 1 (m^2):ℤ))
  let q := (N/D).toNat
  let R := N%D
  let B := N-D-q+1
  let Y := (B/R).toNat
  1 < D → K < q → q < m.minFac → q.Prime → 0 < R → R∣B → q∣Y → IsSquare Y → ¬ IsPrimePow Y

theorem defect_prime (K p : ℕ) (hp : p.Prime) :
    ((K:ℤ)*(p:ℕ)^2-((K:ℤ)-1)*(sigma 1 (p^2):ℤ)) = 1+((p:ℤ)-K)*(p+1) := by
  rw [sigma_one_apply_prime_pow hp]
  norm_num [sum_range_succ]
  ring

theorem core_bridge (h1 : H1) (h2 : H2) (t core : ℕ)
    (ht : 0 < t) (hc : 1 < core) (odd : Odd core) (np : ¬ IsPrimePow core)
    (least : 3^(t*2+1) < core.minFac)
    (eqn : core^2-1=(3^(t*2+1)-1)*(sigma 1 (core^2)-core^2)) : False := by
  let K : ℕ := 3^(t*2+1)
  let p := core.minFac
  let e := core.factorization p
  let m := core / p^e
  have hK : 1 < K := one_lt_pow₀ (by decide : 1  <  (3:ℕ)) (by omega)
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have cn : core≠0 := by omega
  have he : 0 < e := hp.factorization_pos_of_dvd cn core.minFac_dvd
  have mpos : 0 < m := Nat.ordCompl_pos p cn
  have cop : p.Coprime m := Nat.coprime_ordCompl hp cn
  have fac : p^e*m=core := Nat.ordProj_mul_ordCompl_eq_self core p
  have mgt : 1 < m := by
    by_contra! h
    have one : m=1 := by omega
    rw [one,mul_one] at fac
    exact np ((isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,fac⟩)
  have md : m∣core := ⟨p^e,by rw [←fac,mul_comm]⟩
  have hmin : p < m.minFac := by
    have pm := Nat.minFac_prime (show m≠1 by omega)
    have le : p ≤ m.minFac := Nat.minFac_le_of_dvd pm.two_le (dvd_trans m.minFac_dvd md)
    refine lt_of_le_of_ne le ?_
    intro same
    exact hp.coprime_iff_not_dvd.mp cop (same ▸ m.minFac_dvd)
  have ge : core^2 ≤ sigma 1 (core^2) := by
    rw [sigma_one_apply]
    exact single_le_sum (f := id) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors_self _ (pow_ne_zero _ cn))
  have posSq : 1≤core^2 := Nat.succ_le_of_lt (pow_pos (by omega) _)
  change core^2-1=(K-1)*(sigma 1 (core^2)-core^2) at eqn
  have intEq := congrArg (fun x : ℕ => (x:ℤ)) eqn
  push_cast [Nat.cast_sub posSq,Nat.cast_sub ge,Nat.cast_sub hK.le] at intEq
  have eqD : ((K:ℤ)*(core:ℕ)^2-((K:ℤ)-1)*(sigma 1 (core^2):ℤ))=1 := by
    linear_combination intEq
  by_cases pp : IsPrimePow m
  · obtain ⟨q,b,hq,hb,hpow⟩ := (isPrimePow_nat_iff _).mp pp
    have pq : p < q := lt_of_lt_of_le hmin
      (Nat.minFac_le_of_dvd hq.two_le (hpow ▸ dvd_pow_self q (by omega : b≠0)))
    have tw : ((K:ℤ)*((p^e*q^b):ℕ)^2-((K:ℤ)-1)*(sigma 1 ((p^e*q^b)^2):ℤ))=1 := by rw [hpow,fac,eqD]
    obtain ⟨bound,ha,hb'⟩ := two_primes K p q e b hK hp hq least pq he hb tw
    rw [ha,hb'] at tw
    simp only [pow_one] at tw
    have cp := hp.coprime_iff_not_dvd.mpr
      (fun d => pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
    have data := data_of_solution K p q 1 hK hp.pos (lt_trans least pq) hq cp (by decide) (by simpa using tw)
    dsimp only at data
    rw [defect_prime K p hp] at data
    have qid := congrArg Int.toNat data.2.2.1
    simp only [Int.toNat_natCast] at qid
    have Klarge : 3 ≤ K := by
      change 3 ≤ 3^(t*2+1)
      simpa using (pow_le_pow_right₀ (by decide : 1≤(3:ℕ)) (by omega : 1≤t*2+1))
    have res := paired_residues t p q hp hq (lt_of_le_of_lt Klarge least) pq (by simpa [K] using tw)
    have test := h1 t p ht least bound hp res.1
    change p < _ → _ at test
    rw [show 3^(t*2+1)=K from rfl,qid] at test
    apply test pq hq res.2
    simpa [sum_range_succ,add_comm] using data.2.2.2.1
  · have stripped : ((K:ℤ)*((m*p^e):ℕ)^2-((K:ℤ)-1)*(sigma 1 ((m*p^e)^2):ℤ))=1 := by rw [mul_comm m (p^e),fac,eqD]
    have data := data_of_solution K m p e hK mpos least hp cop.symm he stripped
    dsimp only at data
    let N : ℤ := (K:ℤ)*m^2
    let D := ((K:ℤ)*(m:ℕ)^2-((K:ℤ)-1)*(sigma 1 (m^2):ℤ))
    let R := N%D
    have qid : (N/D).toNat=p := by rw [show N/D=(p:ℤ) from data.2.2.1,Int.toNat_natCast]
    have rid : R*(p:ℤ)^(e*2)=N-D-p+1 := data.2.2.2.2.1
    have rpos : 0 < R := data.2.1
    have yid : ((N-D-p+1)/R).toNat=p^(e*2) := by
      rw [←rid,Int.mul_ediv_cancel_left _ rpos.ne']
      norm_cast
    have test := h2 t m ht mgt (odd.of_dvd_nat md) pp
    change 1 < D → K < (N/D).toNat → _ at test
    rw [qid] at test
    change _ → _ → _ → _ → _ → _ → _ at test
    rw [yid] at test
    apply test data.1 least hmin hp rpos ⟨_,rid.symm⟩ (dvd_pow_self p (by omega))
    · exact ⟨p^e,by rw [pow_mul,pow_two]⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨p,e*2,hp,by omega,rfl⟩

theorem main : H1 → H2 → OMA.R_mo_235576_R2.H1 := by
  intro h1 h2 t core ht hc odd np least eqn
  exact core_bridge h1 h2 t core ht hc odd np least eqn

end OMA.R_mo_235576_R2_H1_R1
