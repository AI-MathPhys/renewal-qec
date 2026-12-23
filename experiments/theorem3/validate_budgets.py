"""Calibration check using characteristic functions without per-site binning."""
import numpy as np
import pandas as pd
from scipy.fft import rfft, irfft, rfftfreq
from common import OUT, save
from budgets import deployment, words


def spectrum(d, v, w, margins):
    # Use the exact Fourier coefficients of the calibration measure, and
    # a periodized Laplace kernel via its analytic transform. Grid only the
    # deployment measure. Average over a cell via a triangular filter.
    n, step = 2**22, .000125
    freq = 2*np.pi*rfftfreq(n, step)
    z = margins[:, 0]-margins[:, 1]
    keep = abs(z) < 150
    bins = np.rint(z[keep]/step).astype(np.int64) % n
    amp = np.exp(margins[keep].mean(1))
    start = rfft(np.bincount(bins, amp, minlength=n))
    start *= np.sinc(freq*step/(2*np.pi))**2 / (step*(.25+freq**2))
    a,b = words(v),words(w)
    atom = sum(np.sqrt(p*q)*np.exp(-1j*freq*np.log(p/q)) for p,q in zip(a,b))
    record = atom**d
    # For each log prior odds s evaluate the convolved kernel at -s.
    idx = np.arange(-int(16/step), int(16/step)+1)
    norm = 2*np.cosh(idx*step/2)
    return [np.max(irfft(start*power,n=n)[-idx]/norm) for power in (record,record**2)]


def run():
    data = pd.read_csv(OUT/'budgets.csv')
    rows = []
    for t in data[(data.width==12)&data.d.isin([255,1023,4095,8191,16383])].itertuples():
        m, _ = deployment(t.d,t.v,t.w,10)
        one,two = spectrum(t.d,t.v,t.w,m)
        rows.append(dict(d=t.d,family=t.family,one_spectral=one,two_spectral=two,
                         delta_one=one-t.one_extra,delta_two=two-t.two_extra))
        print(rows[-1],flush=True)
        save("budget_check",rows)


if __name__ == "__main__":
    run()
